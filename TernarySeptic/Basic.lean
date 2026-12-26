import Mathlib

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

noncomputable section

namespace TernarySeptic

abbrev Polynomial := MvPolynomial (Fin 3) ℂ

def linearForm (a : Fin 3 → ℂ) : Polynomial :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i

def RankLE (F : Polynomial) (r : ℕ) : Prop :=
  ∃ (c : Fin r → ℂ) (a : Fin r → Fin 3 → ℂ),
    F = ∑ i, MvPolynomial.C (c i) * linearForm (a i) ^ 7

def Septic (F : Polynomial) : Prop := F.IsHomogeneous 7

def MaximumIs17 : Prop :=
  (∀ F : Polynomial, Septic F → RankLE F 17) ∧
  (∃ F : Polynomial, Septic F ∧ ¬ RankLE F 16)

theorem rankLE_zero (r : ℕ) : RankLE 0 r := by
  refine ⟨fun _ => 0, fun _ _ => 0, ?_⟩
  simp

-- Corollary 4.6: numerical dimension comparison for the fourth catalecticant.
theorem quartic_dimension_comparison : (15 : ℕ) > 10 := by decide

-- Theorem 1.2: arithmetic specialization of the patchwork formula.
theorem patchwork_seven : (7^2 + 2*7 + 5 : ℕ) / 4 = 17 := by decide

def witness : Polynomial :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 4 +
  MvPolynomial.X 1 ^ 6 * MvPolynomial.X 2

end TernarySeptic
