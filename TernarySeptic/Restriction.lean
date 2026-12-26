import TernarySeptic.DoubleSystem
import TernarySeptic.Secants

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 800000

noncomputable section
namespace TernarySeptic
open MvPolynomial Module

namespace ComponentDimension

private def timesLine {P : Polynomial} (hP : P.IsHomogeneous 1) :
    Forms 3 →ₗ[ℂ] Forms 4 where
  toFun D := ⟨P * D.val, hP.mul (show D.val.IsHomogeneous 3 from D.property)⟩
  map_add' D E := Subtype.ext (mul_add P D.val E.val)
  map_smul' u D := Subtype.ext (show P * (u • D.val) = u • (P * D.val) by rw [mul_smul_comm])

theorem quartic_ker (F : Polynomial) (A : Forms 4) :
    A ∈ LinearMap.ker (contraction (pairing F) 4 3) ↔ Apolar F 4 A.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨A.property, fun D hD => LinearMap.congr_fun h (⟨D, hD⟩ : Forms 3)⟩
  · intro h
    exact LinearMap.ext (fun D => h.2 D.val D.property)

/-- The kernel of restriction to P is the image of multiplication
by P on the cubic equations of the first polar. -/
theorem line_kernel {F P : Polynomial} (hP : P.IsHomogeneous 1) (hp : P ≠ 0) :
    finrank ℂ (LinearMap.ker (contraction (Double.polar F P) 3 3)) =
      finrank ℂ (LinearMap.ker (contraction (pairing F) 4 3) ⊓ Double.multiples P 4 : Submodule ℂ (Forms 4)) := by
  let J := LinearMap.ker (contraction (Double.polar F P) 3 3)
  let M := (timesLine hP).comp J.subtype
  have hi : Function.Injective M := by
    intro A B h
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hp (congrArg Subtype.val h)))
  have he : LinearMap.range M =
      LinearMap.ker (contraction (pairing F) 4 3) ⊓ Double.multiples P 4 := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      refine ⟨(quartic_ker F _).mpr ⟨(M D).property, ?_⟩, ⟨D.val.val, rfl⟩⟩
      intro B hB
      change pairing F (P * D.val.val * B) = 0
      rw [mul_assoc]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp D.property) (⟨B,hB⟩ : Forms 3)
    intro A hA
    have ha := (quartic_ker F A).mp hA.1
    obtain ⟨D, hD, hd⟩ := Double.divide_line hP (by decide) ha.1 hA.2
    have hm : (⟨D,hD⟩ : Forms 3) ∈ J := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro B
      change pairing F (P * (D * B.val)) = 0
      rw [← mul_assoc, ← hd]
      exact ha.2 B.val B.property
    exact ⟨⟨⟨D,hD⟩,hm⟩, Subtype.ext hd.symm⟩
  rw [← he, LinearMap.finrank_range_of_inj hi]

private theorem point_kernel {F Q : Polynomial} {x : Fin 3 → ℂ}
    (hQ : Apolar F 4 Q) (hn : eval x Q ≠ 0) :
    finrank ℂ (LinearMap.ker (contraction (pairing F) 4 3) ⊓
      LinearMap.ker (pointEval 4 x) : Submodule ℂ (Forms 4)) + 1 =
      finrank ℂ (LinearMap.ker (contraction (pairing F) 4 3)) := by
  let W := LinearMap.ker (contraction (pairing F) 4 3)
  let K := LinearMap.ker (pointEval 4 x)
  have hl : W ⊓ K < W := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have hq : (⟨Q,hQ.1⟩ : Forms 4) ∈ W := (quartic_ker F _).mpr hQ
    have he : (⟨Q,hQ.1⟩ : Forms 4) ∈ K := (h hq).2
    exact hn he
  have ht := Submodule.finrank_lt_finrank_of_lt hl
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W K
  have hsup := (W ⊔ K : Submodule ℂ (Forms 4)).finrank_le
  have h := (pointEval 4 x).finrank_range_add_finrank_ker
  have h' := (LinearMap.range (pointEval 4 x)).finrank_le
  rw [Module.finrank_self] at h'
  change finrank ℂ _ + finrank ℂ K = _ at h
  change finrank ℂ (W ⊓ K : Submodule ℂ (Forms 4)) + 1 = finrank ℂ W
  omega

theorem restriction {F P Q : Polynomial}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hQ : Apolar F 4 Q) (hn : ¬ P ∣ Q) :
    (finrank ℂ (LinearMap.ker (contraction (Double.polar F P) 3 3)) + 1 ≤
      finrank ℂ (LinearMap.ker (contraction (pairing F) 4 3))) ∧
    ((∀ A, Apolar F 4 A → ∃ c : ℂ, P ∣ A - C c * Q) ↔
      finrank ℂ (LinearMap.ker (contraction (Double.polar F P) 3 3)) + 1 =
        finrank ℂ (LinearMap.ker (contraction (pairing F) 4 3))) := by
  obtain ⟨x, hx, hx'⟩ := Secant.exists_on_line hp hn
  let W := LinearMap.ker (contraction (pairing F) 4 3)
  let K := LinearMap.ker (pointEval 4 x)
  let V := Double.multiples P 4
  have hle : W ⊓ V ≤ W ⊓ K := by
    intro A hA
    refine ⟨hA.1, ?_⟩
    obtain ⟨T, ht⟩ := hA.2
    change eval x A.val = 0
    rw [ht, map_mul, hx, zero_mul]
  have hd : finrank ℂ (W ⊓ K : Submodule ℂ (Forms 4)) + 1 = finrank ℂ W := point_kernel hQ hx'
  rw [line_kernel hP hp.ne_zero]
  refine ⟨(Nat.add_le_add_right (Submodule.finrank_mono hle) 1).trans_eq hd, ?_⟩
  constructor
  · intro hres
    have hge : W ⊓ K ≤ W ⊓ V := by
      intro A hA
      obtain ⟨c, hc⟩ := hres A.val ((quartic_ker F A).mp hA.1)
      have hz : eval x A.val = 0 := hA.2
      have he : eval x (A.val - C c * Q) = 0 := by
        obtain ⟨D, he⟩ := hc
        rw [he, map_mul, hx, zero_mul]
      rw [map_sub, hz, map_mul, eval_C, zero_sub, neg_eq_zero] at he
      rw [(mul_eq_zero.mp he).resolve_right hx', map_zero, zero_mul, sub_zero] at hc
      exact ⟨hA.1, hc⟩
    change finrank ℂ (W ⊓ V : Submodule ℂ (Forms 4)) + 1 = finrank ℂ W
    rw [le_antisymm hle hge, hd]
  intro he A hA
  have hKV : W ⊓ V = W ⊓ K := Submodule.eq_of_le_of_finrank_eq hle
    (Nat.add_right_cancel (he.trans hd.symm))
  let c := eval x A / eval x Q
  let B : Forms 4 := ⟨A - C c * Q, hA.1.sub (hQ.1.C_mul c)⟩
  have hm : B ∈ W ⊓ V := by
    rw [hKV]
    refine ⟨(quartic_ker F _).mpr ⟨B.property, ?_⟩, ?_⟩
    · intro D hD
      change pairing F ((A - C c * Q) * D) = 0
      rw [sub_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_sub, map_smul,
        hA.2 D hD, hQ.2 D hD, smul_zero, sub_zero]
    change eval x (A - C c * Q) = 0
    rw [map_sub, map_mul, eval_C, show c = eval x A / eval x Q from rfl,
      div_mul_cancel₀ _ hx', sub_self]
  exact ⟨c, hm.2⟩

end ComponentDimension

theorem component_le {F P Q : Polynomial}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hQ : Apolar F 4 Q) (hn : ¬ P ∣ Q) :
    finrank ℂ (LinearMap.ker (contraction (Double.polar F P) 3 3)) + 1 ≤
      finrank ℂ (LinearMap.ker (contraction (pairing F) 4 3)) :=
  (ComponentDimension.restriction hP hp hQ hn).1

theorem component_dimension {F P Q : Polynomial}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hQ : Apolar F 4 Q) (hn : ¬ P ∣ Q) :
    (∀ A, Apolar F 4 A → ∃ c : ℂ, P ∣ A - C c * Q) ↔
      finrank ℂ (LinearMap.ker (contraction (Double.polar F P) 3 3)) + 1 =
        finrank ℂ (LinearMap.ker (contraction (pairing F) 4 3)) :=
  (ComponentDimension.restriction hP hp hQ hn).2

end TernarySeptic
end
