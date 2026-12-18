import TensorGaloisTowerAndQuartic
import ArithRenorm.BookSpine.DPRM.Universal
import Mathlib.Computability.Halting

/-!
# Unconditional Single-Ray Sum-of-Squares Quartic DPRM Undecidability (Theorem 1.5(i))

This module closes the DPRM computability gap in `TensorGaloisTowerAndQuartic.lean`
**unconditionally**, importing the bundled DPRM library
`ArithRenorm.BookSpine.DPRM.Universal` (Cameron Freer's Lean 4.36.0 universal Diophantine
polynomial and quadratic lowering) together with Mathlib's `ComputablePred.halting_problem`
and Lagrange's four-square theorem (`Nat.sum_four_squares`).

## Main results

* `TensorGaloisTowerAndQuartic.homogQuad_one`, `homogQuad_homog`, `homogQuad_zero` —
  exact degree-2 homogenization of any quadratic `Hilbert10.PolynomialCode` over `ℤ`.
* `TensorGaloisTowerAndQuartic.halting_zero_not_computable` —
  unconditional undecidability of `fun a => ((Hilbert10.program a).eval 0).Dom`.
* `TensorGaloisTowerAndQuartic.exists_universal_homog_quadratic_system` —
  concrete fixed homogeneous quadratic system `Q_base` over `ℤ` encoding universal halting
  on input `0` with `z 0 = a`.
* `TensorGaloisTowerAndQuartic.single_ray_quartic_budget_one_undecidable_unconditional` —
  **100% unconditional Theorem 1.5(i)** (`¬ ComputablePred` for budget-1 feasibility of
  the concrete single-ray sum-of-squares quartic family `universalQuartic (paramSystem Q_base a)`
  with zero DPRM hypothesis, zero `sorry`, zero custom axioms).
* `TensorGaloisTowerAndQuartic.single_ray_quartic_infinitude_undecidable_unconditional` —
  unconditional undecidability of infinitude of budget-1 integer solutions on the odd-`x` cone coset.
-/

noncomputable section

namespace TensorGaloisTowerAndQuartic

open Hilbert10 Hilbert10.PolynomialCode

/-! ### 1. Exact Degree-2 Homogenization of Quadratic `PolynomialCode`s -/

/-- Homogenization of a monomial of degree `≤ 2` with homogenizing variable `h`. -/
def homogMonomial {M : ℕ} (e : MonomialCode) (z : Fin M → ℤ) (h : ℤ) : ℤ :=
  evalMonomialInt e (List.ofFn z) * h ^ (2 - e.sum)

/-- Homogenization of a quadratic `PolynomialCode` into a homogeneous degree-2 form in `(z, h)`. -/
def homogQuad {M : ℕ} (p : PolynomialCode) (z : Fin M → ℤ) (h : ℤ) : ℤ :=
  (p.terms.map fun term => term.1 * homogMonomial term.2 z h).sum

private theorem list_mul_sum (c : ℤ) : ∀ l : List ℤ, c * l.sum = (l.map (c * ·)).sum
  | [] => by simp
  | a :: as => by simp [list_mul_sum c as, mul_add]

private theorem evalMonomialInt_nil_scale (t : ℤ) :
    ∀ e : MonomialCode,
      evalMonomialInt e [] = t ^ e.sum * evalMonomialInt e []
  | [] => by simp [evalMonomialInt]
  | a :: es => by
    have ih := evalMonomialInt_nil_scale t es
    cases a with
    | zero =>
      simp only [evalMonomialInt, pow_zero, one_mul, List.sum_cons, Nat.zero_add]
      exact ih
    | succ k =>
      simp [evalMonomialInt]

private theorem evalMonomialInt_map_mul (t : ℤ) :
    ∀ (e : MonomialCode) (xs : List ℤ),
      evalMonomialInt e (xs.map (t * ·)) = t ^ e.sum * evalMonomialInt e xs
  | [], _ => by simp [evalMonomialInt]
  | a :: es, [] => by
    simpa only [List.map_nil] using evalMonomialInt_nil_scale t (a :: es)
  | a :: es, v :: vs => by
    simp only [List.map_cons, evalMonomialInt, List.sum_cons,
      evalMonomialInt_map_mul t es vs, mul_pow, pow_add]
    ring

/-- Setting `h = 1` recovers exact integer evaluation `p.evalInt (List.ofFn z)`. -/
theorem homogQuad_one {M : ℕ} (p : PolynomialCode) (z : Fin M → ℤ) :
    homogQuad p z 1 = p.evalInt (List.ofFn z) := by
  simp [homogQuad, homogMonomial, evalInt]

/-- Every `PolynomialCode` with `degreeBound ≤ 2` homogenizes to a genuine degree-2 homogeneous form. -/
theorem homogQuad_homog {M : ℕ} (p : PolynomialCode) (hp : p.degreeBound ≤ 2)
    (t : ℤ) (z : Fin M → ℤ) (h : ℤ) :
    homogQuad p (fun j => t * z j) (t * h) = t ^ 2 * homogQuad p z h := by
  have hofFn : List.ofFn (fun j => t * z j) = (List.ofFn z).map (t * ·) := by
    apply List.ext_getElem <;> simp
  have hdeg := (degreeBound_le_iff p 2).mp hp
  unfold homogQuad homogMonomial
  rw [hofFn, list_mul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun term hterm => ?_
  have hd : term.2.sum ≤ 2 := hdeg term hterm
  simp only [Function.comp_def, evalMonomialInt_map_mul, mul_pow]
  have hpow : t ^ term.2.sum * t ^ (2 - term.2.sum) = t ^ 2 := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  calc term.1 * (t ^ term.2.sum * evalMonomialInt term.2 (List.ofFn z) *
          (t ^ (2 - term.2.sum) * h ^ (2 - term.2.sum)))
      = (t ^ term.2.sum * t ^ (2 - term.2.sum)) *
          (term.1 * (evalMonomialInt term.2 (List.ofFn z) * h ^ (2 - term.2.sum))) := by ring
    _ = t ^ 2 * (term.1 * (evalMonomialInt term.2 (List.ofFn z) * h ^ (2 - term.2.sum))) := by
        rw [hpow]

/-- Every homogenized quadratic `PolynomialCode` vanishes at `(0, 0)`. -/
theorem homogQuad_zero {M : ℕ} (p : PolynomialCode) (hp : p.degreeBound ≤ 2) :
    homogQuad p (0 : Fin M → ℤ) 0 = 0 := by
  have h := homogQuad_homog p hp 0 (0 : Fin M → ℤ) 0
  have h0 : (fun j : Fin M => (0 : ℤ) * (0 : Fin M → ℤ) j) = (0 : Fin M → ℤ) := by
    funext j; simp
  rw [h0] at h
  simpa using h

/-! ### 2. Unconditional Universal Homogeneous Quadratic System over `ℤ` -/

/-- Halting on input `0` under the frozen `Denumerable` code indexing is not computable. -/
theorem halting_zero_not_computable :
    ¬ ComputablePred (fun a : ℕ => ((program a).eval 0).Dom) := by
  intro hcomp
  apply ComputablePred.halting_problem 0
  obtain ⟨inst, h⟩ := hcomp
  have pre : ComputablePred (fun c : Nat.Partrec.Code =>
      ((program (Encodable.encode c)).eval 0).Dom) :=
    ⟨fun c => inst (Encodable.encode c), h.comp Computable.encode⟩
  simpa only [program_encode] using pre

/-- **Universal Homogeneous Quadratic System over `ℤ` (from Bundled DPRM + Four Squares):**
    There exist fixed dimensions `m, r : ℕ` and a fixed family of homogeneous degree-2 forms
    `Q_base : Fin r → (Fin (m + 1) → ℤ) → ℤ → ℤ` such that for every `a : ℕ`:
    `((program a).eval 0).Dom ↔ ∃ z : Fin (m + 1) → ℤ, (∀ i, Q_base i z 1 = 0) ∧ z 0 = a`. -/
theorem exists_universal_homog_quadratic_system :
    ∃ (m r : ℕ) (Q_base : Fin r → (Fin (m + 1) → ℤ) → ℤ → ℤ),
      (∀ i (t : ℤ) (z : Fin (m + 1) → ℤ) (h : ℤ),
        Q_base i (fun j => t * z j) (t * h) = t ^ 2 * Q_base i z h) ∧
      (∀ i, Q_base i 0 0 = 0) ∧
      (∀ a : ℕ, ((program a).eval 0).Dom ↔
        ∃ z : Fin (m + 1) → ℤ, (∀ i : Fin r, Q_base i z 1 = 0) ∧ z 0 = (a : ℤ)) := by
  obtain ⟨k, uCode, huArity, huEval⟩ := exists_universal_code
  let n : ℕ := 3 + k
  let l : ℕ := gateCountFrom uCode n
  let qs : List PolynomialCode := quadraticSystemFrom uCode n
  let N : ℕ := n + l
  have hN3 : 3 ≤ N := by omega
  have hqs_deg : ∀ p ∈ qs, p.degreeBound ≤ 2 :=
    (systemDegreeBound_le_iff qs 2).mp (systemDegreeBound_quadraticSystemFrom_le uCode n)
  have hqs_arity : ∀ p ∈ qs, p.arity ≤ N :=
    (systemArity_le_iff qs N).mp (systemArity_quadraticSystemFrom_le uCode n huArity)
  let m : ℕ := 5 * N - 1
  have hm1 : m + 1 = 5 * N := by omega
  let r : ℕ := qs.length + N + 1
  let Q_base : Fin r → (Fin (m + 1) → ℤ) → ℤ → ℤ := fun idx z h =>
    if h1 : idx.val < qs.length then
      homogQuad qs[idx.val] z h
    else if h2 : idx.val < qs.length + N then
      let i : ℕ := idx.val - qs.length
      z ⟨i, by omega⟩ * h -
        ((z ⟨N + 4 * i, by omega⟩) ^ 2 + (z ⟨N + 4 * i + 1, by omega⟩) ^ 2 +
         (z ⟨N + 4 * i + 2, by omega⟩) ^ 2 + (z ⟨N + 4 * i + 3, by omega⟩) ^ 2)
    else
      z ⟨1, by omega⟩ * h
  have hQ_homog : ∀ idx (t : ℤ) (z : Fin (m + 1) → ℤ) (h : ℤ),
      Q_base idx (fun j => t * z j) (t * h) = t ^ 2 * Q_base idx z h := by
    intro idx t z h
    dsimp only [Q_base]
    split_ifs with h1 h2
    · exact homogQuad_homog qs[idx.val] (hqs_deg _ (List.getElem_mem h1)) t z h
    · ring
    · ring
  have hQ_zero : ∀ idx, Q_base idx 0 0 = 0 := by
    intro idx
    have h := hQ_homog idx 0 (0 : Fin (m + 1) → ℤ) 0
    have h0 : (fun j : Fin (m + 1) => (0 : ℤ) * (0 : Fin (m + 1) → ℤ) j) = (0 : Fin (m + 1) → ℤ) := by
      funext j; simp
    rw [h0] at h
    simpa using h
  refine ⟨m, r, Q_base, hQ_homog, hQ_zero, fun a => ?_⟩
  rw [Part.dom_iff_mem]
  constructor
  · -- Forward: program a halts on 0 → integer solution z of Q_base with z 0 = a
    rintro ⟨y, hy⟩
    obtain ⟨zNat, hzNat⟩ := (huEval a 0 y).mp hy
    have hprefix_len : (List.ofFn ![a, 0, y] ++ List.ofFn zNat).length = n := by
      simp [n]; omega
    obtain ⟨aux, haux_len, hqs_zero⟩ :=
      (eval_eq_zero_iff_exists_aux_from uCode n huArity _ hprefix_len).mp hzNat
    let L : List ℕ := (List.ofFn ![a, 0, y] ++ List.ofFn zNat) ++ aux
    have hL_len : L.length = N := by
      simp [L, n, l, N, haux_len]; omega
    have hfour : ∀ i : Fin N,
        ∃ s : Fin 4 → ℕ, (s 0) ^ 2 + (s 1) ^ 2 + (s 2) ^ 2 + (s 3) ^ 2 = L[i.val]'(by omega) := by
      intro i
      obtain ⟨s0, s1, s2, s3, hs⟩ := Nat.sum_four_squares (L[i.val]'(by omega))
      exact ⟨![s0, s1, s2, s3], by simpa using hs⟩
    choose sqW hsqW using hfour
    let z : Fin (m + 1) → ℤ := fun j =>
      if hj : j.val < N then
        (L[j.val]'(by omega) : ℤ)
      else
        let i : ℕ := (j.val - N) / 4
        let c : ℕ := (j.val - N) % 4
        (sqW ⟨i, by omega⟩ ⟨c, Nat.mod_lt _ (by norm_num)⟩ : ℤ)
    have hz_prefix : List.ofFn z = L.map (Nat.cast : ℕ → ℤ) ++ (List.ofFn z).drop N := by
      apply List.ext_getElem
      · simp [hL_len]; omega
      · intro j hj1 hj2
        by_cases hjN : j < N
        · rw [List.getElem_append_left (by simp [hL_len]; exact hjN)]
          simp only [List.getElem_ofFn, List.getElem_map, z, hjN, ↓reduceDIte]
        · rw [List.getElem_append_right (by simp [hL_len]; omega)]
          simp only [List.length_map, hL_len, List.getElem_drop, List.getElem_ofFn]
          congr 1
          exact Fin.ext (by dsimp; omega)
    refine ⟨z, fun idx => ?_, ?_⟩
    · dsimp only [Q_base]
      split_ifs with h1 h2
      · rw [homogQuad_one, hz_prefix]
        have hp_mem : qs[idx.val] ∈ qs := List.getElem_mem h1
        have hp_ar : qs[idx.val].arity ≤ (L.map (Nat.cast : ℕ → ℤ)).length := by
          simp [hL_len, hqs_arity _ hp_mem]
        rw [evalInt_append_of_arity_le hp_ar, evalInt_map_natCast]
        exact hqs_zero _ hp_mem
      · set i : ℕ := idx.val - qs.length
        have hiN : i < N := by omega
        have hzi : z ⟨i, by omega⟩ = (L[i]'(by omega) : ℤ) := by
          simp [z, hiN]
        have hz4 : ∀ c : Fin 4,
            z ⟨N + 4 * i + c.val, by omega⟩ = (sqW ⟨i, hiN⟩ c : ℤ) := by
          intro c
          have hge : ¬ (N + 4 * i + c.val < N) := by omega
          have hdiv : (N + 4 * i + c.val - N) / 4 = i := by omega
          have hmod : (N + 4 * i + c.val - N) % 4 = c.val := by
            have := c.isLt; omega
          simp only [z, hge, ↓reduceDIte, Nat.cast_inj]
          congr 1
          · exact Fin.ext hdiv
          · exact Fin.ext hmod
        have h0 : z ⟨N + 4 * i, by omega⟩ = (sqW ⟨i, hiN⟩ 0 : ℤ) := by
          simpa using hz4 0
        have h1' : z ⟨N + 4 * i + 1, by omega⟩ = (sqW ⟨i, hiN⟩ 1 : ℤ) := by
          simpa using hz4 1
        have h2' : z ⟨N + 4 * i + 2, by omega⟩ = (sqW ⟨i, hiN⟩ 2 : ℤ) := by
          simpa using hz4 2
        have h3' : z ⟨N + 4 * i + 3, by omega⟩ = (sqW ⟨i, hiN⟩ 3 : ℤ) := by
          simpa using hz4 3
        rw [hzi, h0, h1', h2', h3', mul_one]
        have hsq : ((sqW ⟨i, hiN⟩ 0 : ℤ) ^ 2 + (sqW ⟨i, hiN⟩ 1 : ℤ) ^ 2 +
            (sqW ⟨i, hiN⟩ 2 : ℤ) ^ 2 + (sqW ⟨i, hiN⟩ 3 : ℤ) ^ 2) = (L[i]'(by omega) : ℤ) := by
          exact_mod_cast hsqW ⟨i, hiN⟩
        linarith
      · have h1N : (1 : ℕ) < N := by omega
        have hz1 : z ⟨1, by omega⟩ = (L[1]'(by omega) : ℤ) := by simp [z, h1N]
        have hL1 : L[1]'(by omega) = 0 := by
          simp [L]
        rw [hz1, hL1]; simp
    · have h0N : (0 : ℕ) < N := by omega
      change z ⟨0, by omega⟩ = (a : ℤ)
      have hz0 : z ⟨0, by omega⟩ = (L[0]'(by omega) : ℤ) := by simp [z, h0N]
      have hL0 : L[0]'(by omega) = a := by
        simp [L]
      rw [hz0, hL0]
  · -- Backward: integer solution z of Q_base with z 0 = a → program a halts on 0
    rintro ⟨z, hQ, hz0⟩
    have hz_nonneg : ∀ i : Fin N, 0 ≤ z ⟨i.val, by omega⟩ := by
      intro i
      have hi := hQ ⟨qs.length + i.val, by omega⟩
      have hnot1 : ¬ (qs.length + i.val < qs.length) := by omega
      have hlt2 : qs.length + i.val < qs.length + N := by omega
      simp only [Q_base, hnot1, ↓reduceDIte, hlt2, Nat.add_sub_cancel_left, mul_one] at hi
      have hs0 := sq_nonneg (z ⟨N + 4 * i.val, by omega⟩)
      have hs1 := sq_nonneg (z ⟨N + 4 * i.val + 1, by omega⟩)
      have hs2 := sq_nonneg (z ⟨N + 4 * i.val + 2, by omega⟩)
      have hs3 := sq_nonneg (z ⟨N + 4 * i.val + 3, by omega⟩)
      linarith
    let w : Fin N → ℕ := fun i => (z ⟨i.val, by omega⟩).toNat
    have hw_cast : ∀ i : Fin N, (w i : ℤ) = z ⟨i.val, by omega⟩ := fun i =>
      Int.toNat_of_nonneg (hz_nonneg i)
    have hz_split : List.ofFn z = (List.ofFn w).map (Nat.cast : ℕ → ℤ) ++ (List.ofFn z).drop N := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        by_cases hjN : j < N
        · rw [List.getElem_append_left (by simp; exact hjN)]
          simp only [List.getElem_ofFn, List.getElem_map]
          exact (hw_cast ⟨j, hjN⟩).symm
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_ofFn, List.getElem_drop, List.getElem_ofFn]
          congr 1
          exact Fin.ext (by dsimp; omega)
    have hw0 : w ⟨0, by omega⟩ = a := by
      have h1 : (w ⟨0, by omega⟩ : ℤ) = (a : ℤ) := by
        rw [hw_cast ⟨0, by omega⟩]
        exact hz0
      exact_mod_cast h1
    have hw1 : w ⟨1, by omega⟩ = 0 := by
      have hlast := hQ ⟨qs.length + N, by omega⟩
      have hnot1 : ¬ (qs.length + N < qs.length) := by omega
      have hnot2 : ¬ (qs.length + N < qs.length + N) := by omega
      simp only [Q_base, hnot1, hnot2, ↓reduceDIte, mul_one] at hlast
      have h1 : (w ⟨1, by omega⟩ : ℤ) = 0 := by
        rw [hw_cast ⟨1, by omega⟩]; exact hlast
      exact_mod_cast h1
    let y : ℕ := w ⟨2, by omega⟩
    let zNat : Fin k → ℕ := fun j => w ⟨3 + j.val, by omega⟩
    let aux : List ℕ := (List.ofFn w).drop n
    have haux_len : aux.length = l := by simp [aux, N, n]
    have hw_eq : List.ofFn w = (List.ofFn ![a, 0, y] ++ List.ofFn zNat) ++ aux := by
      apply List.ext_getElem
      · simp [aux, n, N]; omega
      · intro j hj1 hj2
        by_cases hjn : j < n
        · rw [List.getElem_append_left (by simp; omega)]
          by_cases hj3 : j < 3
          · rw [List.getElem_append_left (by simp; exact hj3)]
            simp only [List.getElem_ofFn]
            have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases this with rfl | rfl | rfl
            · exact hw0
            · exact hw1
            · rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn, zNat]
            congr 1
            exact Fin.ext (by dsimp; omega)
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_ofFn, aux, List.getElem_drop,
            List.getElem_ofFn]
          congr 1
          exact Fin.ext (by dsimp; omega)
    have hqs_zero : ∀ p ∈ qs, p.eval ((List.ofFn ![a, 0, y] ++ List.ofFn zNat) ++ aux) = 0 := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have hj_eq := hQ ⟨j, by omega⟩
      simp only [Q_base, hj, ↓reduceDIte, homogQuad_one] at hj_eq
      rw [hz_split] at hj_eq
      have hp_ar : qs[j].arity ≤ ((List.ofFn w).map (Nat.cast : ℕ → ℤ)).length := by
        simp [hqs_arity _ hp]
      rw [evalInt_append_of_arity_le hp_ar, evalInt_map_natCast, hw_eq] at hj_eq
      exact hj_eq
    have hprefix_len : (List.ofFn ![a, 0, y] ++ List.ofFn zNat).length = n := by simp [n]; omega
    have hu0 : uCode.eval (List.ofFn ![a, 0, y] ++ List.ofFn zNat) = 0 :=
      (eval_eq_zero_iff_exists_aux_from uCode n huArity _ hprefix_len).mpr ⟨aux, haux_len, hqs_zero⟩
    exact ⟨y, (huEval a 0 y).mpr ⟨zNat, hu0⟩⟩

/-! ### 3. Unconditional Single-Ray Sum-of-Squares Quartic Undecidability (Theorem 1.5(i)) -/

/-- **Theorem 1.5(i) (Unconditional Single-Ray Sum-of-Squares Quartic Budget-1 Undecidability):**
    With **ZERO DPRM hypothesis**, **ZERO `sorry`**, and **ZERO custom axioms**, there exist
    fixed dimensions `m, r : ℕ` and a fixed family of homogeneous degree-2 forms `Q_base`
    (vanishing at `(0, 0)`) such that for the single-ray sum-of-squares quartic family
    `universalQuartic (paramSystem Q_base a)` — varying ONLY in `2 h² (z 0 - a h)²` —
    deciding budget-1 integer feasibility on the odd-`x` cone coset is undecidable
    (`¬ ComputablePred`). -/
theorem single_ray_quartic_budget_one_undecidable_unconditional :
    ∃ (m r : ℕ) (Q_base : Fin r → (Fin (m + 1) → ℤ) → ℤ → ℤ),
      (∀ i (t : ℤ) (z : Fin (m + 1) → ℤ) (h : ℤ),
        Q_base i (fun j => t * z j) (t * h) = t ^ 2 * Q_base i z h) ∧
      (∀ i, Q_base i 0 0 = 0) ∧
      ¬ ComputablePred (fun a : ℕ =>
        ∃ (x y h : ℤ) (z : Fin (m + 1) → ℤ) (w : Fin 5 → ℤ),
          Odd x ∧ 0 < y ∧ y ≤ x ∧ x ≤ 2 * y ∧ |h| ≤ y ∧
          (∀ j, |z j| ≤ y) ∧ (∀ k, |w k| ≤ y) ∧
          universalQuartic (paramSystem Q_base a) x y h z w ≤ 1) := by
  obtain ⟨m, r, Q_base, hhomog, hzero, hiff⟩ := exists_universal_homog_quadratic_system
  refine ⟨m, r, Q_base, hhomog, hzero, ?_⟩
  have hDPRM : ¬ ComputablePred (fun a : ℕ =>
      ∃ z : Fin (m + 1) → ℤ, (∀ i : Fin r, Q_base i z 1 = 0) ∧ z 0 = (a : ℤ)) := by
    intro hcomp
    exact halting_zero_not_computable (hcomp.of_eq fun a => (hiff a).symm)
  exact single_ray_quartic_budget_one_undecidable Q_base ComputablePred
    (fun h hP => hP.of_eq h) hDPRM

/-- **Theorem 1.5(i) (Unconditional Single-Ray Quartic Infinitude Undecidability):**
    For the same concrete homogeneous single-ray sum-of-squares quartic family, deciding
    whether there exist budget-1 odd-`x` cone integer solutions of arbitrarily large height `y ≥ B`
    (equivalently, infinitely many budget-1 integer solutions) is also unconditionally undecidable. -/
theorem single_ray_quartic_infinitude_undecidable_unconditional :
    ∃ (m r : ℕ) (Q_base : Fin r → (Fin (m + 1) → ℤ) → ℤ → ℤ),
      (∀ i (t : ℤ) (z : Fin (m + 1) → ℤ) (h : ℤ),
        Q_base i (fun j => t * z j) (t * h) = t ^ 2 * Q_base i z h) ∧
      (∀ i, Q_base i 0 0 = 0) ∧
      ¬ ComputablePred (fun a : ℕ =>
        ∀ B : ℕ, ∃ (x y h : ℤ) (z : Fin (m + 1) → ℤ) (w : Fin 5 → ℤ),
          (B : ℤ) ≤ y ∧ Odd x ∧ 0 < y ∧ y ≤ x ∧ x ≤ 2 * y ∧ |h| ≤ y ∧
          (∀ j, |z j| ≤ y) ∧ (∀ k, |w k| ≤ y) ∧
          universalQuartic (paramSystem Q_base a) x y h z w ≤ 1) := by
  obtain ⟨m, r, Q_base, hhomog, hzero, hundec⟩ :=
    single_ray_quartic_budget_one_undecidable_unconditional
  refine ⟨m, r, Q_base, hhomog, hzero, ?_⟩
  intro hinf
  apply hundec
  refine hinf.of_eq fun a => ?_
  constructor
  · intro hall
    rcases hall 0 with ⟨x, y, h, z, w, _, hx_odd, hy_pos, hyx, hxy2, hh, hz, hw, hF⟩
    exact ⟨x, y, h, z, w, hx_odd, hy_pos, hyx, hxy2, hh, hz, hw, hF⟩
  · intro hex B
    have hsol : ∃ z : Fin (m + 1) → ℤ, ∀ i, paramSystem Q_base a i z 1 = 0 :=
      (universalQuartic_soluble_iff_diophantine (paramSystem Q_base a)).mp hex
    rcases hsol with ⟨z, hQ⟩
    let Z : ℤ := ∑ i : Fin (m + 1), (z i) ^ 2
    have hZ_nonneg : 0 ≤ Z := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    let j : ℕ := max B Z.toNat + 1
    have hj_pos : 1 ≤ j := Nat.succ_pos _
    rcases pell_seq_properties j with ⟨hpell, hx_odd, _, hyx, hpos⟩
    rcases hpos hj_pos with ⟨hy_pos, hxy2, hgrow⟩
    set x := (pellPair j).1
    set y := (pellPair j).2
    have hpow_ge : ∀ u : ℕ, (u : ℤ) ≤ 5 ^ u := by
      intro u
      have hnat : u ≤ 5 ^ u := by
        induction u with
        | zero => norm_num
        | succ s ih =>
          have h1 : 1 ≤ 5 ^ s := Nat.one_le_pow s 5 (by norm_num)
          have : 5 ^ (s + 1) = 5 * 5 ^ s := by ring
          omega
      exact_mod_cast hnat
    have hgrow' : 2 * (5 : ℤ) ^ (max B Z.toNat) ≤ y := by simpa [j] using hgrow
    have hZ_le_y : Z ≤ y := by
      have h1 : (Z.toNat : ℤ) ≤ ((max B Z.toNat : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (le_max_right B Z.toNat)
      have h2 := hpow_ge (max B Z.toNat)
      have hZ_eq : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZ_nonneg
      linarith
    have hB_le_y : (B : ℤ) ≤ y := by
      have h1 : (B : ℤ) ≤ ((max B Z.toNat : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (le_max_left B Z.toNat)
      have h2 := hpow_ge (max B Z.toNat)
      linarith
    obtain ⟨w, _, hw_bound, hF⟩ :=
      universalQuartic_sqrt_slack_family (paramSystem Q_base a) z hQ j hj_pos 0
        (by simpa [Z] using hZ_le_y)
    have hz_bound : ∀ i : Fin (m + 1), |z i| ≤ y := by
      intro i
      have hleZ : (z i) ^ 2 ≤ Z :=
        Finset.single_le_sum (fun u _ => sq_nonneg (z u)) (Finset.mem_univ i)
      have hsq : (z i) ^ 2 ≤ y := le_trans hleZ hZ_le_y
      have habs : |z i| ≤ |z i| ^ 2 := by
        by_cases h0 : |z i| = 0
        · simp [h0]
        · have h1 : 1 ≤ |z i| := by
            have := abs_nonneg (z i)
            omega
          nlinarith
      rw [sq_abs] at habs
      linarith
    exact ⟨x, y, 1, z, w, hB_le_y, hx_odd, hy_pos, hyx, hxy2, by rw [abs_one]; omega,
      hz_bound, hw_bound, hF⟩

end TensorGaloisTowerAndQuartic
