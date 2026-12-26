import TernarySeptic.Coprime
import TernarySeptic.Pencil

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySeptic

open MvPolynomial

/-- A coprime pencil through any nonzero apolar quartic has only finitely
many members with a repeated component. -/
theorem exists_reduced_apolar_quartic (F : Polynomial) :
    ∃ q, Apolar F 4 q ∧ Squarefree q := by
  obtain ⟨q, hqn, hq, hap⟩ := exists_apolar_quartic (pairing F)
  obtain ⟨R, hR, hcop⟩ := exists_coprime_apolar F hqn 4 (by decide)
  have hi : ∀ c : ℂ, R ≠ C c * q := by
    intro c he
    have hu : IsUnit q := hcop (dvd_refl q) ⟨C c, he.trans (mul_comm _ _)⟩
    have hd := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hq.totalDegree hqn] at hd
    exact (by decide : (4 : ℕ) ≠ 0) hd
  obtain ⟨i, hwr⟩ := exists_wronskian hqn hi
  have hs : ∀ D : Polynomial, D * D ∣ q → D * D ∣ R → IsUnit D :=
    fun D hd he => hcop ((dvd_mul_right D D).trans hd) ((dvd_mul_right D D).trans he)
  obtain ⟨c, hc⟩ := (pencil_squarefree hwr hs).exists_notMem
  refine ⟨q + C c * R, ⟨hq.add (hR.1.C_mul c), ?_⟩, Classical.byContradiction hc⟩
  intro D hD
  rw [add_mul, mul_assoc, map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, hap D hD,
    hR.2 D hD, smul_zero, add_zero]

theorem rankLE_twenty_six {F : Polynomial} (hF : Septic F) : RankLE F 26 := by
  obtain ⟨q, hq, hs⟩ := exists_reduced_apolar_quartic F
  exact rankLE_of_reduced hF (by decide : 4 ≤ 7) hq.1 hs hq.2

end TernarySeptic

end
