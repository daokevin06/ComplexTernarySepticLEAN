import TernarySeptic.DoubleSystem

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace TernarySeptic.Residual
open MvPolynomial Module

private def linearTimes {P : Polynomial} (hP : P.IsHomogeneous 1) :
    Forms 2 →ₗ[ℂ] Forms 3 where
  toFun V := ⟨P * V.val, hP.mul (show V.val.IsHomogeneous 2 from V.property)⟩
  map_add' V W := Subtype.ext (mul_add _ _ _)
  map_smul' c V := Subtype.ext (show P * (c • V.val) = c • (P * V.val) by
    rw [mul_smul_comm])

/-- Simultaneously lift two quintic equations. The only obstruction
in the cubic kernel is killed by the prescribed second-order contact. -/
theorem solve {F P L U A : Polynomial} (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hpl : ¬ P ∣ L)
    (hU : U.IsHomogeneous 3) (hA : A.IsHomogeneous 3)
    (hq : Apolar F 4 (P * U + L * A))
    (hgen : ∀ D, Apolar F 3 D → ∃ c : ℂ, D = C c * (P * P * P))
    {H : Polynomial} (hH : H.IsHomogeneous 2)
    (hz : pairing F (A * H * (P * P)) = 0) :
    ∃ B : Polynomial, B.IsHomogeneous 4 ∧ Apolar F 5 (U * H + L * B) ∧
      Apolar F 5 (P * B - A * H) := by
  let m := (linearTimes hP).coprod (linearTimes hL)
  let M := (contraction (pairing F) 3 4).comp m
  let e := contraction (pairing F) 5 2
  let a : Forms 5 := ⟨A * H, hA.mul hH⟩
  let u : Forms 5 := ⟨U * H, hU.mul hH⟩
  let g := (e a).coprod (-(e u))
  have hg : g ∈ LinearMap.range M.flip := by
    rw [← LinearMap.dualAnnihilator_ker_eq_range_flip, Submodule.mem_dualAnnihilator]
    rintro ⟨V,T⟩ he
    have hd : Apolar F 3 (P * V.val + L * T.val) := by
      refine ⟨(m (V,T)).property, ?_⟩
      intro W hw
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp he) (⟨W,hw⟩ : Forms 4)
    obtain ⟨c,hc⟩ := hgen _ hd
    have ht : P ∣ T.val := by
      have h : P ∣ L * T.val := by
        apply (dvd_add_right (dvd_mul_right P V.val)).mp
        rw [hc]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      exact (hp.dvd_or_dvd h).resolve_left hpl
    obtain ⟨J,hj,ht'⟩ := Double.divide_line hP (by decide : 1 ≤ 2)
      (show T.val.IsHomogeneous 2 from T.property) ht
    have hv : V.val = C c * (P * P) - L * J := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [ht'] at hc
      linear_combination hc
    change pairing F (A * H * V.val) + -pairing F (U * H * T.val) = 0
    rw [← sub_eq_add_neg, ← map_sub, hv, ht',
      show A * H * (C c * (P * P) - L * J) - U * H * (P * J) =
        C c * (A * H * (P * P)) - (P * U + L * A) * (J * H) by ring,
      map_sub, ← MvPolynomial.smul_eq_C_mul, map_smul, hz, smul_zero, hq.2 _ (hj.mul hH),
      sub_zero]
  obtain ⟨B,hB⟩ := hg
  have eq (V T : Forms 2) :
      pairing F ((P * V.val + L * T.val) * B.val) =
        pairing F (A * H * V.val) + -pairing F (U * H * T.val) :=
    LinearMap.congr_fun hB (V,T)
  have hb : B.val.IsHomogeneous 4 := B.property
  refine ⟨B.val, hb, ⟨(hU.mul hH).add (hL.mul hb), ?_⟩,
    ⟨(hP.mul hb).sub (hA.mul hH), ?_⟩⟩
  · intro D hd
    have h := eq 0 ⟨D,hd⟩
    change pairing F ((P * 0 + L * D) * B.val) =
      pairing F (A * H * 0) + -pairing F (U * H * D) at h
    rw [mul_zero, zero_add, mul_zero, map_zero, zero_add, mul_right_comm] at h
    rw [add_mul, map_add, h, add_neg_cancel]
  · intro D hd
    have h := eq ⟨D,hd⟩ 0
    change pairing F ((P * D + L * 0) * B.val) =
      pairing F (A * H * D) + -pairing F (U * H * 0) at h
    rw [mul_zero, add_zero, mul_zero, map_zero, neg_zero, add_zero, mul_right_comm] at h
    rw [sub_mul, map_sub, h, sub_self]

end TernarySeptic.Residual
end
