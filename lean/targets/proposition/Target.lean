import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (C : Finset (ZMod n)),
      (0 : ZMod n) ∉ C →
      (∀ c ∈ C, -c ∉ C) →
      (SimpleGraph.fromRel fun a b : ZMod n => b - a ∈ C).Connected →
      let H : Matrix (ZMod n) (ZMod n) ℂ :=
        Matrix.of fun a b =>
          if b - a ∈ C then Complex.I else if a - b ∈ C then -Complex.I else 0
      let F : ZMod n → Polynomial ℚ := fun j =>
        C.sum fun c =>
          Polynomial.X ^ (j * c).val - Polynomial.X ^ (-(j * c)).val
      let P : ZMod n → Polynomial ℚ := fun j =>
        Finset.univ.sum fun k : ZMod n =>
          if Polynomial.cyclotomic n ℚ ∣ F k - F j then Polynomial.X ^ k.val else 0
      (∀ v : ZMod n, (∀ k : ℕ, (H ^ k) v 0 = 0) ↔ Nat.Coprime v.val n) ↔
        (∀ d : ℕ, d ∣ n →
          ((∀ j : ZMod n, Polynomial.cyclotomic d ℚ ∣ P j) ↔ d = n))
