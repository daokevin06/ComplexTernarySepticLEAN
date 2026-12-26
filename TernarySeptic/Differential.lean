import TernarySeptic.Apolarity

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

noncomputable section

def coordinateDerivative (i : Fin 3) : Polynomial → Polynomial :=
  fun F => MvPolynomial.pderiv i F

def iteratedPartial (i : Fin 3) : ℕ → Polynomial → Polynomial
  | 0 => id
  | k + 1 => fun F => coordinateDerivative i (iteratedPartial i k F)

def monomialDifferential (a : Fin 3 → ℕ) (F : Polynomial) : Polynomial :=
  iteratedPartial 0 (a 0)
    (iteratedPartial 1 (a 1) (iteratedPartial 2 (a 2) F))

theorem partial_add (i : Fin 3) (F G : Polynomial) :
    coordinateDerivative i (F + G) = coordinateDerivative i F + coordinateDerivative i G := by
  unfold coordinateDerivative
  exact map_add (MvPolynomial.pderiv i) F G

theorem partial_zero (i : Fin 3) : coordinateDerivative i 0 = 0 := by
  unfold coordinateDerivative
  exact map_zero (MvPolynomial.pderiv i)

theorem iteratedPartial_add (i : Fin 3) (k : ℕ) (F G : Polynomial) :
    iteratedPartial i k (F + G) =
      iteratedPartial i k F + iteratedPartial i k G := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iteratedPartial, ih, partial_add]

theorem monomialDifferential_add (a : Fin 3 → ℕ) (F G : Polynomial) :
    monomialDifferential a (F + G) =
      monomialDifferential a F + monomialDifferential a G := by
  simp only [monomialDifferential, iteratedPartial_add]

end

end TernarySeptic
