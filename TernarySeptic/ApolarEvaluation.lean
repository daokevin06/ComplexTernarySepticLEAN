import TernarySeptic.DifferentialEvaluation

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic
open scoped BigOperators
noncomputable section

def fallingFactor (n : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => fallingFactor n k * (n - k : ℕ)

def wordValue (p : Fin 3 → ℂ) : List (Fin 3) → ℂ
  | [] => 1
  | i :: w => p i * wordValue p w

theorem wordCoefficient_factor (p : Fin 3 → ℂ) (w : List (Fin 3)) (n : ℕ) :
    wordCoefficient p w n = fallingFactor n w.length * wordValue p w := by
  induction w with
  | nil => simp [wordCoefficient, fallingFactor, wordValue]
  | cons i w ih =>
    simp only [wordCoefficient, List.length_cons, fallingFactor, wordValue, ih]
    ring

def finiteEvaluation {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (p : Fin 3 → ℂ) : ℂ :=
  ∑ j ∈ s, c j * wordValue p (multiIndexWord (a j))

theorem homogeneous_evaluation {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (p : Fin 3 → ℂ) (n k : ℕ)
    (h : ∀ j ∈ s, (multiIndexWord (a j)).length = k) :
    finiteDifferential s a c (linearForm p ^ n) =
      MvPolynomial.C (fallingFactor n k * finiteEvaluation s a c p) *
        linearForm p ^ (n - k) := by
  rw [finiteDifferential_linearForm_pow s a c p n k h]
  congr 1
  unfold finiteEvaluation
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [wordCoefficient_factor, h j hj]
  simp only [map_mul]
  ring

theorem evaluation_zero_annihilates_power {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (p : Fin 3 → ℂ) (n k : ℕ)
    (h : ∀ j ∈ s, (multiIndexWord (a j)).length = k)
    (hz : finiteEvaluation s a c p = 0) :
    finiteDifferential s a c (linearForm p ^ n) = 0 := by
  rw [homogeneous_evaluation s a c p n k h, hz]
  simp

theorem monomialDifferential_C_mul (a : Fin 3 → ℕ) (c : ℂ) (F : Polynomial) :
    monomialDifferential a (MvPolynomial.C c * F) =
      MvPolynomial.C c * monomialDifferential a F := by
  rw [← derivativeWord_multiIndex, derivativeWord_C_mul, derivativeWord_multiIndex]

theorem finiteDifferential_C_mul {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (b : ℂ) (F : Polynomial) :
    finiteDifferential s a c (MvPolynomial.C b * F) =
      MvPolynomial.C b * finiteDifferential s a c F := by
  unfold finiteDifferential
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [monomialDifferential_C_mul]
  ring

theorem finiteDifferential_zero {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) :
    finiteDifferential s a c 0 = 0 := by
  simpa using finiteDifferential_C_mul s a c 0 (0 : Polynomial)

theorem finiteDifferential_sum {ι κ : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (t : Finset κ) (F : κ → Polynomial) :
    finiteDifferential s a c (∑ j ∈ t, F j) =
      ∑ j ∈ t, finiteDifferential s a c (F j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [finiteDifferential_zero]
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj, finiteDifferential_add, ih]

theorem decomposition_annihilation {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (k r : ℕ)
    (b : Fin r → ℂ) (p : Fin r → Fin 3 → ℂ)
    (h : ∀ j ∈ s, (multiIndexWord (a j)).length = k)
    (hz : ∀ i, finiteEvaluation s a c (p i) = 0) :
    finiteDifferential s a c (∑ i, MvPolynomial.C (b i) * linearForm (p i) ^ 7) = 0 := by
  rw [finiteDifferential_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [finiteDifferential_C_mul, evaluation_zero_annihilates_power s a c (p i) 7 k h (hz i), mul_zero]

end
end TernarySeptic
