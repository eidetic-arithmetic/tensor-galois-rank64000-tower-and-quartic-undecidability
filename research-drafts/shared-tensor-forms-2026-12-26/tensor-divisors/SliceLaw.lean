import Std

/- The Boolean rigidity in the factorization construction. Rectangles
   compare one coordinate against all the other coordinates together.
   All axes may have different types. No Mathlib dependency. -/
namespace SliceLaw

variable {I : Type} [DecidableEq I] {A : I → Type}
abbrev Grid (A : I → Type) := (i : I) → A i

def put (x : Grid A) (i : I) (a : A i) : Grid A :=
  fun j => if h : i = j then h ▸ a else x j

@[simp] theorem here (x : Grid A) (i : I) (a : A i) : put x i a i = a := by
  simp [put]

@[simp] theorem away (x : Grid A) (i : I) (a : A i) (j : I) (h : i ≠ j) :
    put x i a j = x j := by simp [put, h]

def Rect (f : Grid A → Bool) : Prop :=
  ∀ (i : I) (x y : Grid A) (a b : A i),
    ((f (put x i a)).toNat + (f (put y i b)).toNat) % 3 =
    ((f (put x i b)).toNat + (f (put y i a)).toNat) % 3

private theorem binary :
    ∀ a b c d : Bool, a ≠ b →
      (a.toNat + d.toNat) % 3 = (b.toNat + c.toNat) % 3 → a = c ∧ b = d := by
  decide

private theorem cancel :
    ∀ a b c : Bool, (a.toNat + b.toNat) % 3 = (c.toNat + a.toNat) % 3 → b = c := by
  decide

theorem connected (f : Grid A → Bool)
    (h : ∀ i x a b, f (put x i a) = f (put x i b))
    (xs : List I) (x y : Grid A) (same : ∀ i, i ∉ xs → x i = y i) :
    f x = f y := by
  induction xs generalizing x with
  | nil => exact congrArg f (funext fun i => same i (by simp))
  | cons i xs ih =>
    have id : put x i (x i) = x := by
      funext j
      by_cases e : i = j
      · subst j; simp
      · exact away x i _ j e
    have step := h i x (x i) (y i)
    rw [id] at step
    refine step.trans (ih _ ?_)
    intro j hj
    by_cases e : i = j
    · subst j; simp
    · rw [away _ _ _ _ e]
      exact same j (by simp [hj, Ne.symm e])

theorem one_axis (xs : List I) (cover : ∀ i, i ∈ xs)
    (f : Grid A → Bool) (rect : Rect f) (x y : Grid A) (diff : f x ≠ f y) :
    ∃ i, ∀ u v : Grid A, u i = v i → f u = f v := by
  classical
  have edge : ∃ i z a b, f (put z i a) ≠ f (put z i b) := by
    apply Classical.byContradiction
    intro hn
    have no : ∀ i z a b, f (put z i a) = f (put z i b) :=
      fun i z a b => Classical.byContradiction (fun h => hn ⟨i,z,a,b,h⟩)
    exact diff (connected f no xs x y (fun i hn => (hn (cover i)).elim))
  obtain ⟨i, z, a, b, d⟩ := edge
  have anchor (u : Grid A) : f (put u i a) = f (put z i a) :=
    (binary _ _ _ _ d (rect i z u a b)).1.symm
  have fix (u : Grid A) : put u i (u i) = u := by
    funext j
    by_cases e : i = j
    · subst j; simp
    · exact away u i _ j e
  refine ⟨i, ?_⟩
  intro u v eq
  have e := rect i v u a (u i)
  rw [anchor v, anchor u, fix u, eq, fix v] at e
  exact cancel _ _ _ e

#print axioms one_axis
end SliceLaw
