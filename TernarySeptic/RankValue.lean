import TernarySeptic.ReducedQuartic
import TernarySeptic.RankSum

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- Over the complex numbers the scalar on each summand can be
absorbed into the linear form. The zero summand is allowed. -/
theorem rankLE_iff_powers {F : Polynomial} {r : ℕ} :
    RankLE F r ↔ ∃ a : Fin r → Fin 3 → ℂ, F = ∑ i, linearForm (a i) ^ 7 := by
  classical
  constructor
  · rintro ⟨c,a,h⟩
    choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 7) (by decide)
    refine ⟨fun i j => b i * a i j, ?_⟩
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    have he : linearForm (fun j => b i * a i j) = C (b i) * linearForm (a i) := by
      unfold linearForm
      simp only [map_mul, Finset.mul_sum, mul_assoc]
    rw [he, mul_pow, ← map_pow, hb]
  · rintro ⟨a,h⟩
    exact ⟨fun _ => 1, a, by simp only [map_one, one_mul, h]⟩

private theorem has_rank (F : Forms 7) : ∃ r, RankLE F.val r :=
  ⟨26, rankLE_twenty_six F.property⟩

open scoped Classical in
/-- The least number of seventh powers whose sum is the given septic. -/
def waringRank (F : Forms 7) : ℕ := Nat.find (has_rank F)

theorem waringRank_le_iff {F : Forms 7} {r : ℕ} :
    waringRank F ≤ r ↔ RankLE F.val r := by
  classical
  exact ⟨fun h => rankLE_mono (Nat.find_spec (has_rank F)) h,
    fun h => Nat.find_min' (has_rank F) h⟩

theorem greatest_of_maximum (h : MaximumIs17) :
    IsGreatest (Set.range waringRank) 17 := by
  obtain ⟨upper,F,hF,hn⟩ := h
  have hu (G : Forms 7) : waringRank G ≤ 17 := waringRank_le_iff.mpr (upper G.val G.property)
  let G : Forms 7 := ⟨F,hF⟩
  have hl : ¬ waringRank G ≤ 16 := fun e => hn (waringRank_le_iff.mp e)
  refine ⟨⟨G, le_antisymm (hu G) (by omega)⟩, ?_⟩
  rintro _ ⟨H,rfl⟩
  exact hu H

end TernarySeptic
end
