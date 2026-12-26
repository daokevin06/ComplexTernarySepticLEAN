import TernarySeptic.MiddleRank
import TernarySeptic.DoubleSystem

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic
open MvPolynomial Module

namespace QuinticRank

/-- A nonzero column of the second contraction determines its whole
kernel when its image is a line. -/
private theorem detects {g : Polynomial →ₗ[ℂ] ℂ}
    (hr : finrank ℂ (LinearMap.range (contraction g 2 3)) ≤ 1)
    {U H : Polynomial} (hu : U.IsHomogeneous 2) (hh : H.IsHomogeneous 3)
    (hne : g (U * H) ≠ 0)
    {B : Polynomial} (hb : B.IsHomogeneous 2) (he : g (B * H) = 0)
    (T : Polynomial) (ht : T.IsHomogeneous 3) : g (B * T) = 0 := by
  let M := contraction g 2 3
  let u := M.rangeRestrict (⟨U, hu⟩ : Forms 2)
  let b := M.rangeRestrict (⟨B, hb⟩ : Forms 2)
  have hn : u ≠ 0 := fun e => hne
    (LinearMap.congr_fun (congrArg Subtype.val e) (⟨H,hh⟩ : Forms 3))
  have hpos : 0 < finrank ℂ (LinearMap.range M)  := by
    apply Submodule.one_le_finrank_iff.mpr
    intro e
    have hm := LinearMap.mem_range_self M (⟨U,hu⟩ : Forms 2)
    rw [e, Submodule.mem_bot] at hm
    exact hn (Subtype.ext hm)
  have hdim : finrank ℂ (LinearMap.range M) = 1 := le_antisymm hr hpos
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) u hn).mp hdim b
  have ha (A : Polynomial) (hA : A.IsHomogeneous 3) : c * g (U * A) = g (B * A) :=
    LinearMap.congr_fun (congrArg Subtype.val hc) (⟨A,hA⟩ : Forms 3)
  have hc0 := (mul_eq_zero.mp ((ha H hh).trans he)).resolve_right hne
  rw [← ha T ht, hc0, zero_mul]

/-- If all the second derivatives of a nonzero quintic are proportional,
the first derivatives are proportional as well. -/
theorem first_le_one {g : Polynomial →ₗ[ℂ] ℂ}
    (hn : ¬ ∀ D : Polynomial, D.IsHomogeneous 5 → g D = 0)
    (hr : finrank ℂ (LinearMap.range (contraction g 2 3)) ≤ 1) :
    finrank ℂ (LinearMap.range (contraction g 1 4)) ≤ 1 := by
  obtain ⟨i,j,H,hh,he⟩ : ∃ i j : Fin 3, ∃ H : Polynomial, H.IsHomogeneous 3 ∧
      g (X i * X j * H) ≠ 0 := by
    by_contra! h
    apply hn
    intro D hd
    refine homogeneous_succ_induction (k := 4) (fun T => g T = 0) (map_zero _)
      (fun U V hu hv => by
        dsimp only at hu hv ⊢
        rw [map_add, hu, hv, add_zero]) ?_ D hd
    intro i T ht
    refine homogeneous_succ_induction (k := 3) (fun U => g (X i * U) = 0)
      (by simp only [mul_zero, map_zero])
      (fun U V hu hv => by
        dsimp only at hu hv ⊢
        rw [mul_add, map_add, hu, hv, add_zero]) ?_ T ht
    intro j H hH
    dsimp only
    rw [← mul_assoc, h i j H hH]
  let A := contraction g 1 4
  let t : Forms 4 := ⟨X j * H, (isHomogeneous_X ℂ j).mul hh⟩
  let f : Forms 1 →ₗ[ℂ] ℂ := A.flip t
  have hker : LinearMap.ker f ≤ LinearMap.ker A := by
    intro B hB
    have hz : g (B.val * X j * H) = 0 := by
      rw [mul_assoc]
      exact hB
    have hb : B.val.IsHomogeneous 1 := B.property
    have hu := (isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j)
    have hj := detects hr hu hh he (hb.mul (isHomogeneous_X ℂ j)) hz
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro V
    change g (B.val * V.val) = 0
    refine homogeneous_succ_induction (k := 3) (fun U => g (B.val * U) = 0)
      (by simp only [mul_zero, map_zero])
      (fun U W hx hy => by
        dsimp only at hx hy ⊢
        rw [mul_add, map_add, hx, hy, add_zero]) ?_ V.val V.property
    intro k T ht
    change g (B.val * (X k * T)) = 0
    obtain ⟨l,U,hU,hn'⟩ : ∃ l : Fin 3, ∃ U : Polynomial, U.IsHomogeneous 2 ∧
        g (X i * X j * (X l * U)) ≠ 0 := by
      by_contra! h
      apply he
      exact homogeneous_succ_induction (k := 2) (fun W => g (X i * X j * W) = 0)
        (by simp only [mul_zero, map_zero])
        (fun W Z hw hz' => by
          dsimp only at hw hz' ⊢
          rw [mul_add, map_add, hw, hz', add_zero]) h H hh
    have he' : g (X i * X l * (X j * U)) ≠ 0 := by
      rwa [mul_assoc, mul_left_comm (X l) (X j), ← mul_assoc]
    have hk : g (B.val * X k * (X j * U)) = 0 := by
      rw [mul_assoc, mul_left_comm (X k) (X j), ← mul_assoc]
      exact hj _ ((isHomogeneous_X ℂ k).mul hU)
    rw [← mul_assoc]
    exact detects hr ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ l))
      ((isHomogeneous_X ℂ j).mul hU) he' (hb.mul (isHomogeneous_X ℂ k)) hk T ht
  have h := Submodule.finrank_mono hker
  have a := A.finrank_range_add_finrank_ker
  have b := f.finrank_range_add_finrank_ker
  have c := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at c
  change finrank ℂ (LinearMap.range A) ≤ 1
  omega

end QuinticRank
end TernarySeptic
end

noncomputable section
namespace TernarySeptic.QuinticRank
open MvPolynomial Module

private def mult {k a n : ℕ} {P : Polynomial}
    (hP : P.IsHomogeneous k) (e : k + a = n) : Forms a →ₗ[ℂ] Forms n where
  toFun U := ⟨P * U.val, e ▸ hP.mul (show U.val.IsHomogeneous a from U.property)⟩
  map_add' U V := Subtype.ext (mul_add P U.val V.val)
  map_smul' c U := Subtype.ext (show P * (c • U.val) = c • (P * U.val) by
    rw [mul_smul_comm])

/-- The second derivative with respect to any line of a middle-rank
nine septic has second catalecticant rank at least two. -/
theorem two_le {F P : Polynomial} (hr : middleRank F = 9)
    (h₀ : ∀ U, Apolar F 2 U → U = 0) (hP : P.IsHomogeneous 1) (hn : P ≠ 0) :
    2 ≤ finrank ℂ (LinearMap.range (contraction (secondPolar F P) 2 3)) := by
  let A := contraction (pairing F) 3 4
  let B := contraction (secondPolar F P) 1 4
  let m := (mult (hP.mul hP) (show 1 + 1 + 1 = 3 by decide)).comp (LinearMap.ker B).subtype
  have hi : Function.Injective m := by
    intro x y he
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (mul_ne_zero hn hn)
      (congrArg Subtype.val he)))
  have hle : LinearMap.range m ≤ LinearMap.ker A := by
    rintro _ ⟨U,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro D
    change pairing F (P * P * U.val.val * D.val) = 0
    rw [mul_assoc]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp U.property) D
  have hd := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi] at hd
  have a := A.finrank_range_add_finrank_ker
  have b := B.finrank_range_add_finrank_ker
  rw [finrank_forms] at a b
  change middleRank F + _ = 10 at a
  change _ + _ = 3 at b
  by_contra! h
  have he : finrank ℂ (LinearMap.range B) ≤ 1 :=
    first_le_one (g := secondPolar F P) (fun e => mul_ne_zero hn hn (h₀ (P * P) ⟨hP.mul hP, e⟩)) (by
      exact Nat.le_of_lt_succ h)
  omega

theorem nontrivial_restriction {F P : Polynomial} (hr : middleRank F = 9)
    (h₀ : ∀ U, Apolar F 2 U → U = 0) (hP : P.IsHomogeneous 1) (hn : P ≠ 0)
    (hd : finrank ℂ (LinearMap.ker (contraction (Double.polar F P) 3 3)) = 5) :
    ∃ D : Polynomial, D.IsHomogeneous 3 ∧ Apolar F 4 (D * P) ∧ ¬ P ∣ D := by
  let B := contraction (secondPolar F P) 2 3
  let J := LinearMap.ker (contraction (Double.polar F P) 3 3)
  let m := (mult hP (show 1 + 2 = 3 by decide)).comp (LinearMap.ker B).subtype
  by_contra! h
  have hs : J ≤ LinearMap.range m := by
    intro D hD
    have hk := (Double.ker_iff (by decide : 3 + 3 = 6)).mp hD
    have ha : Apolar F 4 (D.val * P) := by
      refine ⟨hk.1.mul hP, ?_⟩
      intro H hh
      rw [mul_comm D.val, mul_assoc]
      exact hk.2 H hh
    obtain ⟨U,hu,he⟩ := Double.divide_line hP (by decide) hk.1 (h D.val hk.1 ha)
    have hm : (⟨U,hu⟩ : Forms 2) ∈ LinearMap.ker B := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro H
      change pairing F (P * P * (U * H.val)) = 0
      rw [mul_assoc, ← mul_assoc P U, ← he]
      exact hk.2 H.val H.property
    exact ⟨⟨⟨U,hu⟩,hm⟩, Subtype.ext he.symm⟩
  have hle := Submodule.finrank_mono hs
  have hm := LinearMap.finrank_range_le m
  have hb := B.finrank_range_add_finrank_ker
  rw [finrank_forms] at hb
  change _ + _ = 6 at hb
  have hr' : 2 ≤ finrank ℂ (LinearMap.range B) := two_le hr h₀ hP hn
  change finrank ℂ J = 5 at hd
  omega

end TernarySeptic.QuinticRank
end
