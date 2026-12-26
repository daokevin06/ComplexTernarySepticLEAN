import TernarySeptic.IteratedPowers

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

open scoped BigOperators

noncomputable section

theorem derivativeWord_add (w : List (Fin 3)) (F G : Polynomial) :
    derivativeWord w (F + G) = derivativeWord w F + derivativeWord w G := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [derivativeWord, ih, partial_add]

theorem derivativeWord_C_mul (w : List (Fin 3)) (c : ℂ) (F : Polynomial) :
    derivativeWord w (MvPolynomial.C c * F) =
      MvPolynomial.C c * derivativeWord w F := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [derivativeWord, ih, coordinateDerivative_C_mul]

theorem derivativeWord_append (u v : List (Fin 3)) (F : Polynomial) :
    derivativeWord (u ++ v) F = derivativeWord u (derivativeWord v F) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp only [List.cons_append, derivativeWord, ih]

theorem derivativeWord_replicate (i : Fin 3) (k : ℕ) (F : Polynomial) :
    derivativeWord (List.replicate k i) F = iteratedPartial i k F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, derivativeWord, iteratedPartial, ih]

def multiIndexWord (a : Fin 3 → ℕ) : List (Fin 3) :=
  List.replicate (a 0) 0 ++ List.replicate (a 1) 1 ++ List.replicate (a 2) 2

theorem derivativeWord_multiIndex (a : Fin 3 → ℕ) (F : Polynomial) :
    derivativeWord (multiIndexWord a) F = monomialDifferential a F := by
  simp only [multiIndexWord, derivativeWord_append, derivativeWord_replicate,
    monomialDifferential]

theorem monomialDifferential_linearForm_pow (a : Fin 3 → ℕ)
    (p : Fin 3 → ℂ) (n : ℕ) :
    monomialDifferential a (linearForm p ^ n) =
      MvPolynomial.C (wordCoefficient p (multiIndexWord a) n) *
        linearForm p ^ (n - (multiIndexWord a).length) := by
  rw [← derivativeWord_multiIndex, derivativeWord_linearForm_pow]

-- A finite coefficient presentation of a constant-coefficient operator.
def finiteDifferential {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (F : Polynomial) : Polynomial :=
  ∑ j ∈ s, MvPolynomial.C (c j) * monomialDifferential (a j) F

theorem finiteDifferential_add {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (F G : Polynomial) :
    finiteDifferential s a c (F + G) =
      finiteDifferential s a c F + finiteDifferential s a c G := by
  simp only [finiteDifferential, monomialDifferential_add, mul_add, Finset.sum_add_distrib]

theorem finiteDifferential_linearForm_pow {ι : Type*} (s : Finset ι)
    (a : ι → Fin 3 → ℕ) (c : ι → ℂ) (p : Fin 3 → ℂ) (n k : ℕ)
    (h : ∀ j ∈ s, (multiIndexWord (a j)).length = k) :
    finiteDifferential s a c (linearForm p ^ n) =
      (∑ j ∈ s, MvPolynomial.C (c j) *
        MvPolynomial.C (wordCoefficient p (multiIndexWord (a j)) n)) *
        linearForm p ^ (n - k) := by
  unfold finiteDifferential
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [monomialDifferential_linearForm_pow, h j hj, mul_assoc]

end

end TernarySeptic
