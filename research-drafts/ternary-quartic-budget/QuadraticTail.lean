import Mathlib.Tactic

/- A complete integer example for the quadratic flag argument.
   Nonzero points of budget one, including the boundary of the cone. -/
namespace QuadraticTail

def N (x y : ℤ) : ℤ := x^2 - 2*y^2
def F (x y z : ℤ) : ℤ := N x y ^ 2 + N x y * z^2 + z^4
def C (x y z : ℤ) : Prop := y ≤ x ∧ x ≤ 2*y ∧ |z| ≤ y

def P : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | m+1 => ((P m).1+2*(P m).2, (P m).1+(P m).2)

theorem step (x y : ℤ) : N (x+2*y) (x+y) = -N x y := by
  unfold N
  ring

theorem bounds (m : ℕ) :
    1 ≤ (P m).2 ∧ (P m).2 ≤ (P m).1 ∧ (P m).1 ≤ 2*(P m).2 := by
  induction m with
  | zero => norm_num [P]
  | succ m ih => simp only [P]; omega

theorem norm (m : ℕ) : N (P m).1 (P m).2 = (-1:ℤ)^(m+1) := by
  induction m with
  | zero => norm_num [P, N]
  | succ m ih => simp only [P, step, ih, pow_succ _ (m+1)]; ring

theorem unique : Function.Injective P := by
  have inc : StrictMono (fun m => (P m).2) := by
    apply strictMono_nat_of_lt_succ
    intro m
    have h := bounds m
    simp only [P]
    omega
  intro m n e
  exact inc.injective (congrArg Prod.snd e)

theorem descend (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hl : -1 ≤ N x y) (hr : N x y ≤ 1) : ∃ n, (x,y) = P n := by
  unfold N at hl hr
  by_cases h : y = 1
  · subst y
    have h' : x = 1 := by nlinarith
    exact ⟨0, by simp [P, h']⟩
  · have h2 : 2 ≤ y := by omega
    have ha : y < x := by
      by_contra! he
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ x+y by omega)]
    have hb : x < 2*y := by
      by_contra! he
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ x+2*y by omega)]
    obtain ⟨n, hn⟩ := descend (2*y-x) (x-y) (by omega) (by omega)
      (by unfold N; nlinarith) (by unfold N; nlinarith)
    refine ⟨n+1, ?_⟩
    rw [P, ←hn]
    simp only [Prod.mk.injEq]
    omega
termination_by y.toNat
decreasing_by omega

theorem cut (x y z : ℤ) (h : F x y z ≤ 1) :
    -1 ≤ N x y ∧ N x y ≤ 1 ∧ (z = 0 ∨ (|z| = 1 ∧ N x y ≤ 0)) := by
  unfold F at h
  have hq : N x y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (N x y + 2*z^2)]
  have hz : z^2 ≤ 1 := by nlinarith [sq_nonneg (2*N x y + z^2), sq_nonneg (z^2-1)]
  have hb : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith
  have hc : -1 ≤ N x y ∧ N x y ≤ 1 := by constructor <;> nlinarith
  refine ⟨hc.1,hc.2,?_⟩
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases z <;> norm_num at h ⊢ <;> nlinarith

theorem classification (x y z : ℤ) :
    (C x y z ∧ F x y z ≤ 1 ∧ 0 < y) ↔
    ∃ m, (x,y) = P m ∧ (z = 0 ∨ (|z| = 1 ∧ (-1:ℤ)^(m+1) = -1)) := by
  constructor
  · rintro ⟨⟨hx,_,_⟩, h, hy⟩
    obtain ⟨hl,hr,hz⟩ := cut x y z h
    obtain ⟨m, he⟩ := descend x y (by omega) hy hl hr
    refine ⟨m, he, ?_⟩
    have hn := norm m
    rw [←he] at hn
    simp only at hn
    rcases hz with h0 | ⟨h1,h2⟩
    · exact Or.inl h0
    · right
      refine ⟨h1,?_⟩
      have ht : ((-1:ℤ)^(m+1))^2 = 1 := by
        rw [←pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      nlinarith
  · rintro ⟨m, he, hz⟩
    have hb := bounds m
    have hn := norm m
    rw [←he] at hb hn
    simp only at hb hn
    have ht : ((-1:ℤ)^(m+1))^2 = 1 := by
      rw [←pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    unfold C F
    rw [hn]
    rcases hz with rfl | ⟨h1,h2⟩
    · norm_num [ht]; omega
    · have hz' : z = 1 ∨ z = -1 := by
        rcases le_total 0 z with h | h
        · rw [abs_of_nonneg h] at h1
          omega
        · rw [abs_of_nonpos h] at h1
          omega
      rcases hz' with rfl | rfl <;> norm_num [h2] <;> omega

theorem machine (x y z : ℤ) :
    F (3*x+4*y) (2*x+3*y) z = F x y z ∧
    F (3*x-4*y) (3*y-2*x) z = F x y z := by
  unfold F N
  constructor <;> ring

end QuadraticTail
#print axioms QuadraticTail.classification
#print axioms QuadraticTail.unique
#print axioms QuadraticTail.machine
