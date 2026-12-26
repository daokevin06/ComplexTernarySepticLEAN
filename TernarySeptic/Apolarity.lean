import TernarySeptic.Rank

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

open scoped BigOperators

noncomputable section

-- A differential operator is represented here by its linear action.
-- Concrete constant-coefficient operators will be constructed separately.
def Annihilates (D : Polynomial →ₗ[ℂ] Polynomial) (F : Polynomial) : Prop :=
  D F = 0

theorem annihilates_add (D : Polynomial →ₗ[ℂ] Polynomial)
    {F G : Polynomial} (hF : Annihilates D F)
    (hG : Annihilates D G) : Annihilates D (F + G) := by
  unfold Annihilates at *
  rw [map_add, hF, hG, add_zero]

theorem annihilates_smul (D : Polynomial →ₗ[ℂ] Polynomial)
    (c : ℂ) {F : Polynomial} (h : Annihilates D F) :
    Annihilates D (c • F) := by
  unfold Annihilates at *
  rw [map_smul, h, smul_zero]

theorem annihilates_sum {ι : Type*} (s : Finset ι)
    (D : Polynomial →ₗ[ℂ] Polynomial) (F : ι → Polynomial)
    (h : ∀ i ∈ s, Annihilates D (F i)) :
    Annihilates D (∑ i ∈ s, F i) := by
  classical
  unfold Annihilates at *
  rw [map_sum]
  exact Finset.sum_eq_zero h

theorem annihilates_comp (D E : Polynomial →ₗ[ℂ] Polynomial)
    {F : Polynomial} (h : Annihilates D F) :
    Annihilates (E.comp D) F := by
  change E (D F) = 0
  rw [show D F = 0 from h, map_zero]

end

end TernarySeptic
