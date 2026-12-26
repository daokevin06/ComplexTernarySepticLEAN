import TernarySeptic.ApolarEvaluation

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic
open scoped BigOperators
noncomputable section

-- Coefficient spaces for homogeneous dual forms.
def DegreeIndex (k : ℕ) := {a : Fin 3 → ℕ // ∑ i, a i = k}

def catalecticantOn {ι : Type*} [Fintype ι]
    (a : ι → Fin 3 → ℕ) (F : Polynomial) :
    (ι → ℂ) →ₗ[ℂ] Polynomial where
  toFun c := finiteDifferential Finset.univ a c F
  map_add' c e := by
    simp only [finiteDifferential, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' b c := by
    change finiteDifferential Finset.univ a (b • c) F =
      b • finiteDifferential Finset.univ a c F
    simp only [finiteDifferential, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

-- Linear algebra step in the sufficient direction of apolarity:
-- a functional killing the kernel of evaluation factors through evaluation.
theorem evaluation_factorization {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (E : V →ₗ[ℂ] W) (f : V →ₗ[ℂ] ℂ)
    (h : LinearMap.ker E ≤ LinearMap.ker f) :
    ∃ g : W →ₗ[ℂ] ℂ, g.comp E = f := by
  change f ∈ LinearMap.range E.dualMap
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  exact (Submodule.mem_dualAnnihilator _).mpr (fun _ hv => LinearMap.mem_ker.mp (h hv))

-- The transposition argument in the conventions, expressed as a pairing identity.
theorem transpose_kernel_orthogonal {U V W : Type*}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (A : U →ₗ[ℂ] W) (B : V →ₗ[ℂ] ℂ)
    (pair : V → W → ℂ)
    (h : ∀ v u, pair v (A u) = 0 ∨ B v ≠ 0)
    (v : V) (hv : v ∈ LinearMap.ker B) (u : U) :
    pair v (A u) = 0 := by
  rcases h v u with hz | hn
  · exact hz
  · exact False.elim (hn (LinearMap.mem_ker.mp hv))

-- Lemma 2.1: the scalar comparison after commuting two operators.
theorem independent_power_coefficients {u v : Polynomial}
    (h : LinearIndependent ℂ (fun i : Fin 2 => if i = 0 then u else v))
    (a b : ℂ) (he : a • u = b • v) : a = 0 ∧ b = 0 := by
  classical
  have hh := (Fintype.linearIndependent_iff.mp h)
    (fun i : Fin 2 => if i = 0 then a else -b)
  have hz : ∑ i : Fin 2, (if i = 0 then a else -b) •
      (if i = 0 then u else v) = 0 := by
    simp [Fin.sum_univ_two, he]
  have ha := hh hz (0 : Fin 2)
  have hb := hh hz (1 : Fin 2)
  simpa using And.intro ha hb

end
end TernarySeptic
