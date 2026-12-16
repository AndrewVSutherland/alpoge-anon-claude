import Mathlib
import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjoint
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.idealMvPowerSeries
open PureShimura PureShimura.Dt PureShimura.L Matrix Module

section
variable {D E : Dt} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def sliceInProof_17 {R : Type} (a : MatrixMvPolynomialCondition E.n R) (i : Fin j) : MatrixMvPolynomialCondition D.n R := fun k => a (e (i, k))

theorem sliceEqA {R : Type} (a : MatrixMvPolynomialCondition E.n R) : PureShimuraBounds.U.fromBlocksIdentity e (sliceInProof_17 e a) = a := funext fun k => by simp [PureShimuraBounds.U.fromBlocksIdentity, sliceInProof_17]
theorem sliceEqP {R : Type} (p : Fin j → MatrixMvPolynomialCondition D.n R) : sliceInProof_17 e (PureShimuraBounds.U.fromBlocksIdentity e p) = p :=
  funext fun i => funext fun k => by simp [PureShimuraBounds.U.fromBlocksIdentity, sliceInProof_17]

theorem sliceIdentity_6 (h : PureShimuraBounds.U.submoduleInProof_12 e) (R : Type) [CommRing R] (a b : MatrixMvPolynomialCondition E.n R) (i : Fin j) :
    sliceInProof_17 e (ad E.L R a *ᵥ b) i = ad D.L R (sliceInProof_17 e a i) *ᵥ sliceInProof_17 e b i := by
  have := h.1 R (sliceInProof_17 e a) (sliceInProof_17 e b)
  rw [sliceEqA, sliceEqA] at this
  rw [this, sliceEqP]

def linearMapFunLeft_3 (R : Type) [CommRing R] (i : Fin j) : MatrixMvPolynomialCondition E.n R →ₗ[R] MatrixMvPolynomialCondition D.n R := LinearMap.funLeft R R fun k => e (i, k)
theorem sliceIdentity_16 (R : Type) [CommRing R] (i : Fin j) (a : MatrixMvPolynomialCondition E.n R) : linearMapFunLeft_3 e R i a = sliceInProof_17 e a i := rfl
end

section
variable {D : Dt}
def carrierAddMem_2 (U : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n where
  carrier := {x | ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U}
  add_mem' := fun {a b} ha hb u hu => by rw [addIdentity_2, add_mulVec]; exact U.add_mem (ha u hu) (hb u hu)
  zero_mem' := fun u _ => by rw [valueEqZero, zero_mulVec]; exact U.zero_mem
  smul_mem' := fun c a ha u hu => by rw [matrixMapSmulEq, smul_mulVec]; exact U.smul_mem c (ha u hu)

theorem subInProof_172 (U : CoeffConstantZeroCondition D.n) : D.Sub (carrierAddMem_2 U) := fun x hx x' hx' u hu => by
  show ad D.L ℚ (ad D.L ℚ x *ᵥ x') *ᵥ u ∈ U
  rw [eq_sub_of_add_eq (arithmeticEqMvPolynomial x x' u).symm]
  exact U.sub_mem (hx _ (hx' u hu)) (hx' _ (hx u hu))

theorem submoduleMembership_166 {U : CoeffConstantZeroCondition D.n} {y₀ y : MatrixMvPolynomialCondition D.n ℝ} (hN : D.SubSubmoduleCondition U y₀) (hy : y ∈ D.submoduleSubmodule U y₀) :
    ∀ x ∈ U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U := fun x hx => by
  have h : y = y₀ + (y - y₀) := (add_sub_cancel y₀ y).symm
  rw [h, addIdentity_2, add_mulVec]
  exact (submoduleInProof_2 U).add_mem (hN.2.2 x hx) (lieSub_2 hN.2.1 _ hy.2 _ (submoduleMembership hx))

theorem submoduleMembership_167 {U : CoeffConstantZeroCondition D.n} {y₀ y : MatrixMvPolynomialCondition D.n ℝ} (hN : D.SubSubmoduleCondition U y₀) (hy : y ∈ D.submoduleSubmodule U y₀) : D.SubSubmoduleCondition U y :=
  ⟨hy.1, hN.2.1, submoduleMembership_166 hN hy⟩

theorem submoduleMembershipMem {U : CoeffConstantZeroCondition D.n} {y₀ y : MatrixMvPolynomialCondition D.n ℝ} (hN : D.SubSubmoduleCondition U y₀) (hy : y ∈ D.submoduleSubmodule U y₀) (φ : ℝ →ₗ[ℚ] ℚ) :
    φ ∘ y ∈ carrierAddMem_2 U := fun u hu => by
  rw [← matrixIdentityMapNegEq]
  exact toRMemSubmodule.1 (submoduleMembership_166 hN hy u hu) φ

theorem yMemSubmodule_17 {y : MatrixMvPolynomialCondition D.n ℝ} : y ∈ submoduleInProof_2 (D.subDep y) := submoduleIff_9.2 fun _ h => h.2

theorem subSubDep (y : MatrixMvPolynomialCondition D.n ℝ) : D.Sub (D.subDep y) := subSInf fun _ h => h.1

theorem comapIdentityMemIntegralBound_5 {V : CoeffConstantZeroCondition D.n} {w : MatrixMvPolynomialCondition D.n ℝ} (h : w ∈ submoduleInProof_2 V) : comapIdentity w ∈ integralBound V :=
  toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 h (φ.comp Complex.ofRealHom.toRatAlgHom.toLinearMap)

theorem comapIdentityIdentity_54 {y w : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) :
    D.pm y *ᵥ comapIdentity w = (2 : ℂ)⁻¹ • (Complex.I • comapIdentity (ad D.L ℝ y *ᵥ w) + comapIdentity w) := by
  have h1 : D.ofRealIdentity_2 y *ᵥ comapIdentity w = comapIdentity (ad D.L ℝ y *ᵥ w) := by rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal]
  have h2 : D.ofRealIdentity_2 y *ᵥ comapIdentity (ad D.L ℝ y *ᵥ w) = - comapIdentity w := by
    rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, mulVecLinApplyMulVecMulVecEq hy hw]; funext k; simp [comapIdentity]
  rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h1, h2, sub_neg_eq_add]

theorem comapIdentityMemIntegralBound_2 {V : CoeffConstantZeroCondition D.n} {y w : MatrixMvPolynomialCondition D.n ℝ} (hV : D.SubSubmoduleCondition V y) (hw : w ∈ submoduleInProof_2 V ⊓ D.pp y) : D.pm y *ᵥ comapIdentity w ∈ integralBound V := by
  rw [comapIdentityIdentity_54 hV.1 hw.2]
  exact (integralBound V).smul_mem _ ((integralBound V).add_mem ((integralBound V).smul_mem _ (comapIdentityMemIntegralBound_5 (wMembership hV.2.2 w hw.1))) (comapIdentityMemIntegralBound_5 hw.1))

theorem wEqZero_17 {y w : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) (h0 : D.pm y *ᵥ comapIdentity w = 0) : w = 0 := by
  rw [comapIdentityIdentity_54 hy hw, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · funext k
    have := congrArg (fun v => (v k).re) h0
    simpa [comapIdentity] using this

theorem finrankBound_127 {V : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} (hV : D.SubSubmoduleCondition V y) {S : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)}
    (hS : ∀ w ∈ submoduleInProof_2 V ⊓ D.pp y, D.pm y *ᵥ comapIdentity w ∈ S) : finrank ℝ ↥(submoduleInProof_2 V ⊓ D.pp y) ≤ 2 * finrank ℂ S := by
  let g : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℂ := ((D.pm y).mulVecLin.restrictScalars ℝ).comp (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
  have hg : ∀ w, g w = D.pm y *ᵥ comapIdentity w := fun _ => rfl
  let f : ↥(submoduleInProof_2 V ⊓ D.pp y) →ₗ[ℝ] ↥(S.restrictScalars ℝ) :=
    LinearMap.codRestrict _ (g.comp (submoduleInProof_2 V ⊓ D.pp y).subtype) fun w => by
      show g w.1 ∈ S
      rw [hg]; exact hS w.1 w.2
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    have h0 : g a.1 = 0 := congrArg Subtype.val ha
    rw [hg] at h0
    exact Subtype.ext (wEqZero_17 hV.1 a.2.2 h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : finrank ℝ ↥(S.restrictScalars ℝ) = 2 * finrank ℂ S := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ↥(S.restrictScalars ℝ), Complex.finrank_real_complex,
      (Submodule.restrictScalarsEquiv ℝ ℂ (MatrixMvPolynomialCondition D.n ℂ) S).finrank_eq]
  omega
end

section
variable {D E : Dt} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def subDepComap (U : CoeffConstantZeroCondition D.n) (p : Fin j → MatrixMvPolynomialCondition D.n ℝ) : CoeffConstantZeroCondition E.n :=
  (⨅ i, ((D.subDep (p i) ⊓ carrierAddMem_2 U).comap (linearMapFunLeft_3 e ℚ i))) ⊓ ⨅ i, ⨅ i', U.comap (linearMapFunLeft_3 e ℚ i - linearMapFunLeft_3 e ℚ i')

theorem subDepIff_4 {U : CoeffConstantZeroCondition D.n} {p : Fin j → MatrixMvPolynomialCondition D.n ℝ} {a : MatrixMvPolynomialCondition E.n ℚ} : a ∈ subDepComap e U p ↔
    (∀ i, sliceInProof_17 e a i ∈ D.subDep (p i) ∧ sliceInProof_17 e a i ∈ carrierAddMem_2 U) ∧ ∀ i i', sliceInProof_17 e a i - sliceInProof_17 e a i' ∈ U := by
  simp only [subDepComap, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, sliceIdentity_16]

theorem subInProof_174 (hP : PureShimuraBounds.U.submoduleInProof_12 e) (U : CoeffConstantZeroCondition D.n) (p : Fin j → MatrixMvPolynomialCondition D.n ℝ) : E.Sub (subDepComap e U p) := by
  intro a ha b hb
  rw [subDepIff_4] at ha hb ⊢
  refine ⟨fun i => ?_, fun i i' => ?_⟩ <;> simp only [sliceIdentity_6 e hP]
  · exact ⟨subSubDep _ _ (ha.1 i).1 _ (hb.1 i).1, subInProof_172 U _ (ha.1 i).2 _ (hb.1 i).2⟩
  · have e1 : ad D.L ℚ (sliceInProof_17 e a i) *ᵥ sliceInProof_17 e b i - ad D.L ℚ (sliceInProof_17 e a i') *ᵥ sliceInProof_17 e b i' =
        ad D.L ℚ (sliceInProof_17 e a i - sliceInProof_17 e a i') *ᵥ sliceInProof_17 e b i + ad D.L ℚ (sliceInProof_17 e a i') *ᵥ (sliceInProof_17 e b i - sliceInProof_17 e b i') := by
      rw [subIdentity, sub_mulVec, mulVec_sub]; abel
    rw [e1, mulVecDotProductEq (sliceInProof_17 e a i - sliceInProof_17 e a i')]
    exact U.add_mem (U.neg_mem ((hb.1 i).2 _ (ha.2 i i'))) ((ha.1 i').2 _ (hb.2 i i'))

theorem submoduleMembership_153 {U : CoeffConstantZeroCondition D.n} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {p : Fin j → MatrixMvPolynomialCondition D.n ℝ} (hN : D.SubSubmoduleCondition U y₀) (hw : ∀ i, p i ∈ D.submoduleSubmodule U y₀) :
    PureShimuraBounds.U.fromBlocksIdentity e p ∈ submoduleInProof_2 (subDepComap e U p) := by
  refine toRMemSubmodule.2 fun φ => (subDepIff_4 e).2 ?_
  have s : ∀ i, sliceInProof_17 e (φ ∘ PureShimuraBounds.U.fromBlocksIdentity e p) i = φ ∘ p i := fun i => by
    funext k; simp [sliceInProof_17, PureShimuraBounds.U.fromBlocksIdentity]
  simp only [s]
  refine ⟨fun i => ⟨toRMemSubmodule.1 yMemSubmodule_17 φ, submoduleMembershipMem hN (hw i) φ⟩, fun i i' => ?_⟩
  have m : p i - p i' ∈ submoduleInProof_2 U := by
    have := (submoduleInProof_2 U).sub_mem (hw i).2 (hw i').2
    rwa [sub_sub_sub_cancel_right] at this
  have := toRMemSubmodule.1 m φ
  convert this using 1
  funext k; simp

theorem finrankBound_89 (hP : PureShimuraBounds.U.submoduleInProof_12 e) (hj : 0 < j) {U : CoeffConstantZeroCondition D.n} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {p : Fin j → MatrixMvPolynomialCondition D.n ℝ}
    (hN : D.SubSubmoduleCondition U y₀) (hw : ∀ i, p i ∈ D.submoduleSubmodule U y₀) :
    finrank ℝ ↥(submoduleInProof_2 (subDepComap e U p) ⊓ E.pp (PureShimuraBounds.U.fromBlocksIdentity e p)) ≤
      D.n + ∑ i, finrank ℝ ↥(submoduleInProof_2 (U ⊓ D.subDep (p i)) ⊓ D.pp (p i)) := by
  set W := submoduleInProof_2 (subDepComap e U p) ⊓ E.pp (PureShimuraBounds.U.fromBlocksIdentity e p)
  let i₀ : Fin j := ⟨0, hj⟩
  let Ψ : ↥W →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ := (linearMapFunLeft_3 e ℝ i₀).comp W.subtype
  have hK : ∀ w : ↥(LinearMap.ker Ψ), ∀ i, sliceInProof_17 e w.1.1 i ∈ submoduleInProof_2 (U ⊓ D.subDep (p i)) ⊓ D.pp (p i) := by
    intro w i
    have h0 : sliceInProof_17 e w.1.1 i₀ = 0 := LinearMap.mem_ker.1 w.2
    constructor
    · refine toRMemSubmodule.2 fun φ => ?_
      have m := (subDepIff_4 e).1 (toRMemSubmodule.1 w.1.2.1 φ)
      have z : sliceInProof_17 e (φ ∘ w.1.1) i₀ = 0 := by
        show φ ∘ sliceInProof_17 e w.1.1 i₀ = 0
        rw [h0]; funext k; exact φ.map_zero
      have := m.2 i i₀
      rw [z, sub_zero] at this
      exact ⟨this, (m.1 i).1⟩
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 w.1.2.2
      refine LinearMap.mem_range.2 ⟨sliceInProof_17 e z i, ?_⟩
      rw [← hz]
      simp only [mulVecLin_apply]
      rw [sliceIdentity_6 e hP, sliceEqP]
  let Θ : ↥(LinearMap.ker Ψ) →ₗ[ℝ] (∀ i, ↥(submoduleInProof_2 (U ⊓ D.subDep (p i)) ⊓ D.pp (p i))) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((linearMapFunLeft_3 e ℝ i).comp (W.subtype.comp (LinearMap.ker Ψ).subtype))
      fun w => hK w i
  have inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun w hw => by
    have h1 : ∀ i, sliceInProof_17 e w.1.1 i = 0 := fun i => congrArg Subtype.val (congrFun hw i)
    have h2 : w.1.1 = 0 := by
      rw [← sliceEqA e w.1.1]; funext k; simp [PureShimuraBounds.U.fromBlocksIdentity, h1]
    exact Subtype.ext (Subtype.ext h2)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h3 : finrank ℝ ↥(LinearMap.range Ψ) ≤ D.n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  omega
end

theorem lowOneApply : PureShimuraBounds.U.LieFinrankCondition := by
  intro D E j e _ hP U y₀ p hN hw
  show finrank ℝ ↥(submoduleInProof_2 (E.subDep (PureShimuraBounds.U.fromBlocksIdentity e p)) ⊓ E.pp (PureShimuraBounds.U.fromBlocksIdentity e p)) / 2 ≤ _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hE : E.n = 0 := by simpa using (Fintype.card_congr e).symm
    have := Submodule.finrank_le (submoduleInProof_2 (E.subDep (PureShimuraBounds.U.fromBlocksIdentity e p)) ⊓ E.pp (PureShimuraBounds.U.fromBlocksIdentity e p))
    rw [Module.finrank_fin_fun] at this
    omega
  · have hmt : E.subDep (PureShimuraBounds.U.fromBlocksIdentity e p) ≤ subDepComap e U p := sInf_le ⟨subInProof_174 e hP U p, submoduleMembership_153 e hN hw⟩
    have a1 : finrank ℝ ↥(submoduleInProof_2 (E.subDep (PureShimuraBounds.U.fromBlocksIdentity e p)) ⊓ E.pp (PureShimuraBounds.U.fromBlocksIdentity e p)) ≤
        finrank ℝ ↥(submoduleInProof_2 (subDepComap e U p) ⊓ E.pp (PureShimuraBounds.U.fromBlocksIdentity e p)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (submoduleIff_2.2 hmt))
    have a2 := finrankBound_89 e hP hj hN hw
    have a3 : ∀ i, finrank ℝ ↥(submoduleInProof_2 (U ⊓ D.subDep (p i)) ⊓ D.pp (p i)) ≤
        2 * finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.subDep (p i)) (p i)) := fun i => by
      have hV : D.SubSubmoduleCondition (U ⊓ D.subDep (p i)) (p i) := submoduleIdentityMulVecLinApply (submoduleMembership_167 hN (hw i)) (submoduleSpanInduction (subDep_2 (hw i).1))
      refine finrankBound_127 hV fun w hw' => ?_
      have m := comapIdentityMemIntegralBound_2 hV hw'
      rw [integralBoundIdentity] at m
      exact ⟨⟨m.1, LinearMap.mem_range.2 ⟨comapIdentity w, rfl⟩⟩, ⟨m.2, LinearMap.mem_range.2 ⟨comapIdentity w, rfl⟩⟩⟩
    have a4Impl := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a3 i
    rw [← Finset.mul_sum] at a4Impl
    omega

end PureShimuraBounds.U.idealMvPowerSeries
