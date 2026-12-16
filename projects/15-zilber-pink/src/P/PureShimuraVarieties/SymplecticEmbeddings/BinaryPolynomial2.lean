import Mathlib
import P.PureShimuraVarieties.SymplecticEmbeddings.IsKillingLieAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open LieAlgebra LieSubalgebra

theorem valueEqZero_1134 {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (n : ℕ) (y : V) (hy : (f ^ n) y = 0) : f y = 0 := by
  have hp' : ∀ v ∈ LinearMap.ker (f ^ n), f v ∈ LinearMap.ker (f ^ n) := by
    intro v hvImpl
    simp only [LinearMap.mem_ker] at hvImpl ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hvImpl, map_zero]
  have hp : LinearMap.ker (f ^ n) ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; exact fun v hvImpl => hp' v hvImpl
  have key : ∀ (m : ℕ) (v : LinearMap.ker (f ^ n)), (((f.restrict hp') ^ m) v : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, ← Module.End.mul_apply,
        ← pow_succ']
  have h0 : f.restrict hp' = 0 := by
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple _ (hf.restrict hp)
    refine ⟨n, ?_⟩
    ext v
    rw [key]
    simp
  have := congrArg (fun g : Module.End ℂ (LinearMap.ker (f ^ n)) => ((g ⟨y, hy⟩ : LinearMap.ker (f ^ n)) : V)) h0
  simpa [LinearMap.restrict_coe_apply] using this

theorem isCartanSubalgebraMemK {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (x : 𝔤) (hx : (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple) :
    ∃ K : LieSubalgebra ℂ 𝔤, K.IsCartanSubalgebra ∧ x ∈ K := by
  have hC : ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_engel_iff ℂ x y).mp hy
    simpa using valueEqZero_1134 _ hx n y hn
  obtain ⟨c, hc⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (engel ℂ x)
  have hxK : x ∈ (engel ℂ c).map (engel ℂ x).incl := by
    rw [mem_map]
    refine ⟨⟨x, self_mem_engel ℂ x⟩, (mem_engel_iff ℂ c _).mpr ⟨1, ?_⟩, rfl⟩
    apply Subtype.ext
    have h1 : ⁅x, (c : 𝔤)⁆ = 0 := hC c c.2
    simp only [pow_one, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    rw [← lie_skew, h1, neg_zero]
  refine ⟨(engel ℂ c).map (engel ℂ x).incl, ⟨?_, ?_⟩, hxK⟩
  · have e := LieSubalgebra.equivMapOfInjective (engel ℂ x).incl (engel ℂ c)
      (fun a b h => Subtype.ext h)
    exact e.nilpotent_iff_equiv_nilpotent.mp hc.nilpotent
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro n hn
    rw [mem_normalizer_iff] at hn
    have h1 := hn x hxK
    rw [mem_map] at h1
    obtain ⟨z, -, hz⟩ := h1
    have hnCImpl : n ∈ engel ℂ x := by
      rw [mem_engel_iff]
      refine ⟨2, ?_⟩
      have h2 : ⁅x, ⁅n, x⁆⁆ = 0 := by rw [← hz]; exact hC z z.2
      rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew x n, lie_neg, h2, neg_zero]
    have hnN : (⟨n, hnCImpl⟩ : engel ℂ x) ∈ (engel ℂ c).normalizer := by
      rw [mem_normalizer_iff]
      intro y hy
      have h3 := hn y (by rw [mem_map]; exact ⟨y, hy, rfl⟩)
      rw [mem_map] at h3
      obtain ⟨w, hw, hw'⟩ := h3
      have : w = ⁅(⟨n, hnCImpl⟩ : engel ℂ x), y⁆ := Subtype.ext hw'
      rw [← this]; exact hw
    rw [hc.self_normalizing] at hnN
    rw [mem_map]
    exact ⟨_, hnN, rfl⟩


section Aut
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def endInProof_23 (e : 𝔤) : Module.End ℂ 𝔤 :=
  ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤), (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j

theorem finrankEqZero (f : Module.End ℂ 𝔤) (hf : IsNilpotent f) :
    f ^ Module.finrank ℂ 𝔤 = 0 := by
  obtain ⟨m, hm⟩ := hf
  have h := Module.End.ker_pow_le_ker_pow_finrank f m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

local instance instModuleInProof_3 : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℂ)

def lieDerivationExp (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieDerivation.exp (LieDerivation.ad ℂ 𝔤 e)
    (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact he)

theorem unfoldLieDerivationEq (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    lieDerivationExp e he y = endInProof_23 e y := by
  unfold lieDerivationExp
  rw [LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply,
    IsNilpotent.exp_eq_sum (finrankEqZero _ he), endInProof_23, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  show (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y) =
    ((j.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y)
  simp

def isNilpotentLieAlgebra : (w : List 𝔤) → (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  | [], _ => LieEquiv.refl
  | e :: w, h => (isNilpotentLieAlgebra w fun a ha => h a (List.mem_cons_of_mem e ha)).trans
      (lieDerivationExp e (h e List.mem_cons_self))

theorem prodIdentity_120 (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    isNilpotentLieAlgebra w h y = (w.map endInProof_23).prod y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [isNilpotentLieAlgebra, LieEquiv.trans_apply, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [unfoldLieDerivationEq, ih]

omit [FiniteDimensional ℂ 𝔤] in
theorem lieSubalgebraMembership (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (y z : 𝔤) (hz : z ∈ LieSubalgebra.engel ℂ y) :
    σ z ∈ LieSubalgebra.engel ℂ (σ y) := by
  rw [LieSubalgebra.mem_engel_iff] at hz ⊢
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have key : ∀ m (v : 𝔤), (LieAlgebra.ad ℂ 𝔤 (σ y) ^ m) (σ v) = σ ((LieAlgebra.ad ℂ 𝔤 y ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieEquiv.map_lie]
  rw [key, hn, map_zero]

theorem isNilpotentExpEq (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (hNeInProof : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e))) (x : 𝔤) :
    (lieDerivationExp e he).symm x = lieDerivationExp (-e) hNeInProof x := by
  show IsNilpotent.exp (-(LieDerivation.ad ℂ 𝔤 e).toLinearMap) x =
    IsNilpotent.exp (LieDerivation.ad ℂ 𝔤 (-e)).toLinearMap x
  rw [map_neg]; rfl

end Aut

def LieRingLieAlgebraCondition_7 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (y : 𝔤),
  (LieSubalgebra.engel ℂ y).IsCartanSubalgebra →
  ∃ w : List 𝔤, (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map endInProof_23).prod y ∈ H

def LieRingLieAlgebraCondition_6 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (K : LieSubalgebra ℂ 𝔤) [K.IsCartanSubalgebra],
  ∃ y ∈ K, LieSubalgebra.engel ℂ y = K

theorem valueEqZero_1439 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] :
    ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ = 0 := fun a ha b hb =>
  congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)

theorem haveIProdIdentity (hc : LieRingLieAlgebraCondition_7) (hg : LieRingLieAlgebraCondition_6) : NumberFieldValuationSubringCondition := by
  intro 𝔤 _ _ _ _ H _ x hx
  obtain ⟨K, hK, hxK⟩ := isCartanSubalgebraMemK x hx
  haveI := hK
  obtain ⟨y, hIsIntegralIdentity, hValueNonneg_46⟩ := hg 𝔤 K
  obtain ⟨w, hw, hwy⟩ := hc 𝔤 H y (hValueNonneg_46 ▸ hK)
  set σ := isNilpotentLieAlgebra w hw
  have powersInProof : σ y ∈ H := by rw [prodIdentity_120]; exact hwy
  have hHK : ∀ h ∈ H, σ.symm h ∈ K := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ y) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact valueEqZero_1439 H _ powersInProof _ hh⟩
    have h2 := lieSubalgebraMembership σ.symm (σ y) h h1
    rw [LieEquiv.symm_apply_apply, hValueNonneg_46] at h2
    exact h2
  have fderivInProof_22 : ∀ k ∈ K, σ k ∈ H := by
    intro k hk
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅k, σ.symm h⁆ = 0 := valueEqZero_1439 K _ hk _ (hHK h hh)
    have h4 : ⁅σ k, h⁆ = σ ⁅k, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]
    exact H.zero_mem
  refine ⟨w, hw, ?_⟩
  change (w.map endInProof_23).prod x ∈ H
  rw [← prodIdentity_120 w hw]
  exact fderivInProof_22 x hxK

theorem lieModuleWeight_2 : LieRingLieAlgebraCondition_6 := by
  intro 𝔤 _ _ _ _ K _
  classical
  have hex : ∃ y0Impl : K, ∀ χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero}, (χ.1 : K → ℂ) y0Impl ≠ 0 := by
    obtain ⟨y0Impl, hy0⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero} => (χ.1.toLinear : Module.Dual ℂ K))
      (fun χ => by
        by_contra hc
        push Not at hc
        exact χ.2 (by ext x; exact hc x))
    exact ⟨y0Impl, fun χ => hy0 χ⟩
  obtain ⟨y0Impl, hy0⟩ := hex
  refine ⟨(y0Impl : 𝔤), y0Impl.2, ?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ (y0Impl : 𝔤) z).mp hz
    have hT : LieModule.toEnd ℂ K 𝔤 y0Impl = LieAlgebra.ad ℂ 𝔤 (y0Impl : 𝔤) := by
      ext v; simp
    have hz0Impl : z ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) y0Impl := by
      rw [LieModule.mem_genWeightSpaceOf]
      exact ⟨n, by simpa [hT] using hn⟩
    have htop : z ∈ ⨆ χ : K → ℂ, LieModule.genWeightSpace 𝔤 χ := by
      rw [LieModule.iSup_genWeightSpace_eq_top]; exact LieSubmodule.mem_top z
    rw [iSup_split_single _ (0 : K → ℂ)] at htop
    have hB : (⨆ (χ : K → ℂ) (_ : χ ≠ 0), LieModule.genWeightSpace 𝔤 χ) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ 0), LieModule.genWeightSpaceOf 𝔤 μ y0Impl := by
      refine iSup₂_le fun χ hχ => ?_
      by_cases hb : LieModule.genWeightSpace 𝔤 χ = ⊥
      · rw [hb]; exact bot_le
      · have hNeInProof : χ y0Impl ≠ 0 := hy0 ⟨⟨χ, hb⟩, fun h => hχ h⟩
        exact (LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 y0Impl χ).trans
          (le_iSup₂_of_le (χ y0Impl) hNeInProof le_rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ z).mp htop
    have ha0 : a ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) y0Impl := by
      have := LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 y0Impl (0 : K → ℂ) ha
      simpa using this
    have hb0Impl : b ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) y0Impl := by
      have : b = z - a := by rw [← hab]; abel
      rw [this]; exact sub_mem hz0Impl ha0
    have hdis := (LieModule.iSupIndep_genWeightSpaceOf ℂ K 𝔤 y0Impl) (0 : ℂ)
    have hb' : b = 0 := by
      have := hdis.le_bot ((LieSubmodule.mem_inf _ _ b).mpr ⟨hb0Impl, hB hb⟩)
      simpa using this
    have hza : z = a := by rw [← hab, hb', add_zero]
    rw [hza]
    have h0 := LieAlgebra.rootSpace_zero_eq ℂ 𝔤 K
    have : a ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := ha
    rw [h0] at this
    exact this
  · intro h hh
    rw [LieSubalgebra.mem_engel_iff]
    exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact valueEqZero_1439 K _ y0Impl.2 _ hh⟩

theorem binaryPolynomial_54 (hc : LieRingLieAlgebraCondition_7) : NumberFieldValuationSubringCondition := haveIProdIdentity hc lieModuleWeight_2

section Analytic
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def finrankInProof_15 : 𝔤 ≃ₗ[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) := (Module.finBasis ℂ 𝔤).equivFun

def finrankInProof_14 (A : Module.End ℂ 𝔤) :
    (Fin (Module.finrank ℂ 𝔤) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((finrankInProof_15.toLinearMap ∘ₗ A) ∘ₗ (finrankInProof_15 (𝔤 := 𝔤)).symm.toLinearMap)

theorem finrankIdentity_121 (A : Module.End ℂ 𝔤) (v : Fin (Module.finrank ℂ 𝔤) → ℂ) :
    finrankInProof_14 A v = finrankInProof_15 (A (finrankInProof_15.symm v)) := rfl

theorem finrankIdentity_120 (A B : Module.End ℂ 𝔤) : finrankInProof_14 (A * B) = finrankInProof_14 A * finrankInProof_14 B := by
  ext1 v; simp [finrankIdentity_121]

theorem finrankEqOne_5 : finrankInProof_14 (1 : Module.End ℂ 𝔤) = 1 := by
  ext1 v; simp [finrankIdentity_121]

theorem finrankIdentity_89 (l : List (Module.End ℂ 𝔤)) : finrankInProof_14 l.prod = (l.map finrankInProof_14).prod := by
  induction l with
  | nil => simp [finrankEqOne_5]
  | cons a l ih => simp [finrankIdentity_120, ih]

theorem finrankIdentity_74 (s : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Module.End ℂ 𝔤) :
    finrankInProof_14 (∑ j ∈ s, c j • A j) = ∑ j ∈ s, c j • finrankInProof_14 (A j) := by
  ext1 v; simp [finrankIdentity_121, map_sum, map_smul]

end Analytic

theorem hasStrictDerivAtGtRange {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (N : ℕ) (hN : 2 ≤ N)
    (A : ℕ → W) :
    HasStrictDerivAt (fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
      (A 1) 0 := by
  have h := HasStrictDerivAt.sum (u := Finset.range N) (x := (0 : ℂ))
    (A := fun j c => (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
    (fun j _ => ((hasStrictDerivAt_pow j (0 : ℂ)).mul_const ((j.factorial : ℂ)⁻¹)).smul_const (A j))
  have hf : (∑ i ∈ Finset.range N, fun c : ℂ => (c ^ i * (i.factorial : ℂ)⁻¹) • A i) =
      fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j := by
    funext c; simp [Finset.sum_apply]
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | _ | j
    · simp
    · exact absurd rfl hj
    · simp
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem hasStrictFDerivAtGtProd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] {ι : Type*} (l : List ι) (f : ι → P → 𝔸) (f' : ι → P →L[ℂ] 𝔸) (x : P)
    (h1 : ∀ i, f i x = 1) (hd : ∀ i, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun p => (l.map fun i => f i p).prod) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasStrictFDerivAt_const (1 : 𝔸) x
  | cons i l ih =>
    have hg : (l.map fun i => f i x).prod = 1 := by
      rw [List.prod_eq_one]; intro a ha; obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; exact h1 j
    have h := (hd i).mul' ih
    rw [h1 i, hg, one_smul] at h
    have hf : (fun p => ((i :: l).map fun i => f i p).prod) =
        (f i * fun p => (l.map fun i => f i p).prod) := by
      funext p; simp
    rw [hf]
    refine h.congr_fderiv ?_
    rw [List.map_cons, List.sum_cons, add_comm]
    congr 1
    ext1 v; simp

section engelInProof
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem rangeIdentity_270 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    endInProof_23 (c • e) = ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤 + 1 + 1),
      (c ^ j * (j.factorial : ℂ)⁻¹) • LieAlgebra.ad ℂ 𝔤 e ^ j := by
  unfold endInProof_23
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 := finrankEqZero _ he
  have h1 : LieAlgebra.ad ℂ 𝔤 e ^ (Module.finrank ℂ 𝔤 + 1) = 0 := by rw [pow_succ, h0, zero_mul]
  rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_pow, smul_smul, mul_comm]

omit [FiniteDimensional ℂ 𝔤] in
theorem isNilpotentLieAlgebra_2 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    IsNilpotent (LieAlgebra.ad ℂ 𝔤 (c • e)) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by rw [map_smul, smul_pow, hk, smul_zero]⟩

theorem finrankIdentity_116 (A : Module.End ℂ 𝔤) (z : 𝔤) : finrankInProof_15 (A z) = finrankInProof_14 A (finrankInProof_15 z) := by
  rw [finrankIdentity_121, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem finrankMemNhds [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra]
    (h0 : 𝔤) (listHeightLog : h0 ∈ H) (hreg : LieSubalgebra.engel ℂ h0 = H) :
    finrankInProof_15 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ H, v = (w.map endInProof_23).prod z} ∈ nhds (finrankInProof_15 h0) := by
  classical
  let ι := {χ : LieModule.Weight ℂ H 𝔤 // χ.IsNonZero}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ x ∈ LieAlgebra.rootSpace H (i.1 : H → ℂ), x ≠ 0 :=
    fun i => i.1.exists_ne_zero
  choose e hSubmoduleIdentity_11 hAlgebraMapDistinct_9 using hex
  have hχ : ∀ i : ι, (i.1 : H → ℂ) ≠ 0 := fun i h => i.2 h
  have hnil : ∀ i, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (e i)) := fun i =>
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace (H := H) (hχ i) (hSubmoduleIdentity_11 i)
  have hbrImpl : ∀ i : ι, ⁅e i, h0⁆ = -((i.1 : H → ℂ) ⟨h0, listHeightLog⟩) • e i := fun i => by
    have h := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hSubmoduleIdentity_11 i) ⟨h0, listHeightLog⟩
    change ⁅h0, e i⁆ = _ at h
    rw [← lie_skew, h, neg_smul]
  have hvalImpl : ∀ i : ι, (i.1 : H → ℂ) ⟨h0, listHeightLog⟩ ≠ 0 := by
    intro i hi
    have h1 : e i ∈ LieSubalgebra.engel ℂ h0 := by
      rw [LieSubalgebra.mem_engel_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, LieAlgebra.ad_apply, ← lie_skew, hbrImpl i, hi, neg_zero, zero_smul, neg_zero]
    rw [hreg] at h1
    have h2 : e i ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H]; exact h1
    have hd : Disjoint (LieModule.genWeightSpace 𝔤 (i.1 : H → ℂ))
        (LieModule.genWeightSpace 𝔤 (0 : H → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ H 𝔤).pairwiseDisjoint (hχ i)
    have := hd.le_bot ((LieSubmodule.mem_inf _ _ _).mpr ⟨hSubmoduleIdentity_11 i, h2⟩)
    exact hAlgebraMapDistinct_9 i (by simpa using this)
  let n := Module.finrank ℂ 𝔤
  let l := (Finset.univ : Finset ι).toList
  let b := Module.finBasis ℂ H
  let m := Module.finrank ℂ H
  obtain ⟨hEngel_2, hdefImpl⟩ : ∃ hEngel_2 : ι → ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), hEngel_2 = fun i c =>
      ∑ j ∈ Finset.range (n + 1 + 1), (c ^ j * (j.factorial : ℂ)⁻¹) •
        finrankInProof_14 (LieAlgebra.ad ℂ 𝔤 (e i) ^ j) := ⟨_, rfl⟩
  have hfexp : ∀ i c, hEngel_2 i c = finrankInProof_14 (endInProof_23 (c • e i)) := fun i c => by
    rw [hdefImpl, rangeIdentity_270 (e i) (hnil i) c, finrankIdentity_74]
  have hEngel : ∀ i, hEngel_2 i 0 = 1 := fun i => by
    rw [hdefImpl]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [finrankEqOne_5]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  let FrameCondition : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    (finrankInProof_15.toLinearMap ∘ₗ H.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let F : (ι → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) := fun p =>
    (l.map fun i => hEngel_2 i (p.1 i)).prod (finrankInProof_15 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
  have himgImpl : ∀ p, F p ∈ finrankInProof_15 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w,
      IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧ ∃ z ∈ H, v = (w.map endInProof_23).prod z} := by
    intro p
    refine ⟨((l.map fun i => p.1 i • e i).map endInProof_23).prod (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)),
      ⟨l.map fun i => p.1 i • e i, ?_, _, H.add_mem listHeightLog (b.equivFun.symm p.2).2, rfl⟩, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact isNilpotentLieAlgebra_2 _ (hnil i) _
    · rw [finrankIdentity_116, finrankIdentity_89, List.map_map, List.map_map]
      simp only [F, hfexp, Function.comp_def]
  obtain ⟨f', hf'⟩ : ∃ f' : ι → ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      f' = fun i =>
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (finrankInProof_14 (LieAlgebra.ad ℂ 𝔤 (e i) ^ 1))).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) :=
    ⟨_, rfl⟩
  have hd1Impl : ∀ i, HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => hEngel_2 i (p.1 i)) (f' i) 0 := by
    intro i
    have hg := hasStrictDerivAtGtRange (W := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (n + 1 + 1) (by omega)
      (fun j => finrankInProof_14 (LieAlgebra.ad ℂ 𝔤 (e i) ^ j))
    have hf : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => p.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) 0 :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt
    rw [hdefImpl, hf']
    exact HasStrictFDerivAt.comp (0 : (ι → ℂ) × (Fin m → ℂ)) (hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg) hf
  have hprodImpl : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => hEngel_2 i (p.1 i)).prod)
      (l.map f').sum 0 :=
    hasStrictFDerivAtGtProd l (fun i p => hEngel_2 i (p.1 i)) f' (0 : (ι → ℂ) × (Fin m → ℂ)) (fun i => hEngel i) hd1Impl
  have hu : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) =>
      finrankInProof_15 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
      (FrameCondition.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) 0 := by
    have : (fun p : (ι → ℂ) × (Fin m → ℂ) => finrankInProof_15 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))) =
        fun p => finrankInProof_15 h0 + (FrameCondition.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) p := by
      funext p; rw [map_add]; rfl
    rw [this]
    exact ((FrameCondition.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt).const_add _
  have hF := hprodImpl.clm_apply hu
  have hc0 : ∀ i, hEngel_2 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i) = 1 := fun i => hEngel i
  let G' : ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] (Fin n → ℂ) :=
    FrameCondition.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ)) +
      (∑ k, (ContinuousLinearMap.proj k).smulRight (finrankInProof_15 ⁅e k, h0⁆)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))
  have hFinrankIdentity_66 : ∀ t s, G' (t, s) = FrameCondition s + ∑ k, t k • finrankInProof_15 ⁅e k, h0⁆ := fun t s => by
    simp [G']
  have heq : ((fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => hEngel_2 i (p.1 i)).prod) 0).comp
      (FrameCondition.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) +
      ((l.map f').sum).flip (finrankInProof_15 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤)))
      = G' := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨t, s⟩ := p
    rw [hFinrankIdentity_66]
    simp only [hc0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, l, Finset.sum_map_toList, hf']
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [finrankIdentity_121, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  have hMap_2 := hF.congr_fderiv heq
  have hH : ∀ z ∈ H, finrankInProof_15 z ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun z hz =>
    ⟨(0, b.equivFun ⟨z, hz⟩), by
      change G' (0, b.equivFun ⟨z, hz⟩) = finrankInProof_15 z
      rw [hFinrankIdentity_66]; simp [FrameCondition]⟩
  have hE : ∀ i, finrankInProof_15 (e i) ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun i => by
    refine ⟨(Pi.single i (-((i.1 : H → ℂ) ⟨h0, listHeightLog⟩))⁻¹, 0), ?_⟩
    change G' (Pi.single i (-((i.1 : H → ℂ) ⟨h0, listHeightLog⟩))⁻¹, 0) = finrankInProof_15 (e i)
    rw [hFinrankIdentity_66]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, hbrImpl i, map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (hvalImpl i)),
        one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := finrankInProof_15.surjective v
    let LtPowSelfCondition : Submodule ℂ 𝔤 := (LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))).comap (finrankInProof_15 : 𝔤 ≃ₗ[ℂ] _).toLinearMap
    suffices g ∈ LtPowSelfCondition from this
    have hle : ∀ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤) ≤ LtPowSelfCondition := by
      intro χ x hx
      by_cases hz : χ.IsZero
      · have h0Impl : (χ : H → ℂ) = 0 := hz
        have hx' : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by rw [← h0Impl]; exact hx
        rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H] at hx'
        exact hH x hx'
      · let i : ι := ⟨χ, hz⟩
        have hfr := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hz
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e i, hSubmoduleIdentity_11 i⟩ : LieAlgebra.rootSpace H χ)
          (fun h => hAlgebraMapDistinct_9 i (congrArg Subtype.val h))).mp hfr ⟨x, hx⟩
        have hxc : x = c • e i := (congrArg Subtype.val hc).symm
        show finrankInProof_15 x ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))
        rw [hxc, map_smul]
        exact Submodule.smul_mem _ c (hE i)
    have htop : (⨆ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤)) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℂ H 𝔤)
    have : (⊤ : Submodule ℂ 𝔤) ≤ LtPowSelfCondition := htop ▸ iSup_le hle
    exact this Submodule.mem_top
  have hmapImpl := hMap_2.map_nhds_eq_of_surj hsurj
  have hmem := Filter.image_mem_map (m := fun p : (ι → ℂ) × (Fin m → ℂ) =>
    (l.map fun i => hEngel_2 i (p.1 i)).prod (finrankInProof_15 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))))
    (Filter.univ_mem (f := nhds (0 : (ι → ℂ) × (Fin m → ℂ))))
  rw [hmapImpl] at hmem
  have hctr : (l.map fun i => hEngel_2 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i)).prod
      (finrankInProof_15 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤))) = finrankInProof_15 h0 := by
    simp [hEngel]
  rw [hctr] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨p, -, rfl⟩
  exact himgImpl p
end engelInProof

section Core
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem memAppendLeftIdentity (w₁ w₂ : List 𝔤) (h : ∀ e ∈ w₁ ++ w₂, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (x : 𝔤) : isNilpotentLieAlgebra (w₁ ++ w₂) h x = isNilpotentLieAlgebra w₁ (fun e he => h e (List.mem_append_left _ he))
      (isNilpotentLieAlgebra w₂ (fun e he => h e (List.mem_append_right _ he)) x) := by
  rw [prodIdentity_120, prodIdentity_120, prodIdentity_120, List.map_append, List.prod_append,
    Module.End.mul_apply]

def IsNilpotentLieAlgebraCondition (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  ∃ (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)), ∀ x, σ x = isNilpotentLieAlgebra w h x

theorem binaryPolynomial_16 {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsNilpotentLieAlgebraCondition σ) (h : ∀ x, τ x = σ x) : IsNilpotentLieAlgebraCondition τ := by
  obtain ⟨w, hw, e⟩ := hσ
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem memAppendElim {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsNilpotentLieAlgebraCondition σ) (hτ : IsNilpotentLieAlgebraCondition τ) : IsNilpotentLieAlgebraCondition (σ.trans τ) := by
  obtain ⟨w₁, h₁, e₁⟩ := hσ
  obtain ⟨w₂, h₂, e₂⟩ := hτ
  refine ⟨w₂ ++ w₁, fun e he => (List.mem_append.mp he).elim (h₂ e) (h₁ e), fun x => ?_⟩
  rw [memAppendLeftIdentity, LieEquiv.trans_apply, e₁, e₂]

theorem nilCons_5 (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) :
    IsNilpotentLieAlgebraCondition (isNilpotentLieAlgebra w h).symm := by
  induction w with
  | nil => exact ⟨[], fun e he => by simp at he, fun x => rfl⟩
  | cons e w ih =>
    have he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e) := h e List.mem_cons_self
    have hNeInProof : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e)) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by rw [map_neg, neg_pow, hk, mul_zero]⟩
    have h1 : IsNilpotentLieAlgebraCondition (lieDerivationExp e he).symm :=
      ⟨[-e], fun a ha => by rw [List.mem_singleton.mp ha]; exact hNeInProof, fun x => by
        rw [isNilpotentExpEq e he hNeInProof]; rfl⟩
    exact binaryPolynomial_16 (memAppendElim h1 (ih _)) fun x => rfl

theorem lieEquivNilCons {σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsNilpotentLieAlgebraCondition σ) : IsNilpotentLieAlgebraCondition σ.symm := by
  obtain ⟨w, h, e⟩ := hσ
  have : σ = isNilpotentLieAlgebra w h := LieEquiv.ext e
  subst this
  exact nilCons_5 w h

def binaryPolynomial_30 (L : LieSubalgebra ℂ 𝔤) : Set 𝔤 := {v | ∃ σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, IsNilpotentLieAlgebraCondition σ ∧ σ v ∈ L}

theorem lieSubalgebraIff_2 [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra]
    (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (v : 𝔤) (hvImpl : σ v ∈ L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra)
    (x : 𝔤) : x ∈ LieSubalgebra.engel ℂ v ↔ σ x ∈ L := by
  have hLe : ∀ h ∈ L, σ.symm h ∈ LieSubalgebra.engel ℂ v := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ v) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact valueEqZero_1439 L _ hvImpl _ hh⟩
    have h2 := lieSubalgebraMembership σ.symm (σ v) h h1
    rwa [LieEquiv.symm_apply_apply] at h2
  constructor
  · intro hx
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := L), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅x, σ.symm h⁆ = 0 := by
      haveI := hc
      exact valueEqZero_1439 (LieSubalgebra.engel ℂ v) _ hx _ (hLe h hh)
    have h4 : ⁅σ x, h⁆ = σ ⁅x, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]; exact L.zero_mem
  · intro hx
    have := hLe _ hx
    rwa [LieEquiv.symm_apply_apply] at this

theorem lieSubalgebraEngel_2 (x : 𝔤) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (Module.finrank ℂ 𝔤 : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set matrixInProof_7 : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot matrixInProof_7 from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) matrixInProof_7 le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank ℂ (LieSubalgebra.engel ℂ x) ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

theorem finrankMemNhds_2 [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra] (v : 𝔤)
    (hvImpl : v ∈ binaryPolynomial_30 L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra) :
    finrankInProof_15 '' binaryPolynomial_30 L ∈ nhds (finrankInProof_15 v) := by
  obtain ⟨σ, hσ, supportedInProof⟩ := hvImpl
  have hz : LieSubalgebra.engel ℂ (σ v) = L := by
    ext x
    constructor
    · intro hx
      have h1 := lieSubalgebraMembership σ.symm (σ v) x hx
      rw [LieEquiv.symm_apply_apply] at h1
      have := (lieSubalgebraIff_2 L σ v supportedInProof hc _).mp h1
      rwa [LieEquiv.apply_symm_apply] at this
    · intro hx
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact valueEqZero_1439 L _ supportedInProof _ hx⟩
  have h0 := finrankMemNhds L (σ v) supportedInProof hz
  have hsub : {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ L, v = (w.map endInProof_23).prod z} ⊆ binaryPolynomial_30 L := by
    rintro _ ⟨w, hw, z, hIntermediateFieldMembership, rfl⟩
    refine ⟨(isNilpotentLieAlgebra w hw).symm, nilCons_5 w hw, ?_⟩
    rw [← prodIdentity_120 w hw, LieEquiv.symm_apply_apply]; exact hIntermediateFieldMembership
  have h1 : finrankInProof_15 '' binaryPolynomial_30 L ∈ nhds (finrankInProof_15 (σ v)) :=
    Filter.mem_of_superset h0 (Set.image_mono hsub)
  let T : (Fin (Module.finrank ℂ 𝔤) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    ((finrankInProof_15.symm.trans σ.symm.toLinearEquiv).trans finrankInProof_15).toContinuousLinearEquiv
  have hT : ∀ u, T (finrankInProof_15 u) = finrankInProof_15 (σ.symm u) := fun u => by
    simp [T]
  have h2 : T '' (finrankInProof_15 '' binaryPolynomial_30 L) ∈ nhds (T (finrankInProof_15 (σ v))) :=
    T.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [hT, LieEquiv.symm_apply_apply] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨u, ⟨τ, hτ, hSupportedEqBy⟩, rfl⟩, rfl⟩
  refine ⟨σ.symm u, ⟨σ.trans τ, memAppendElim hσ hτ, ?_⟩, (hT u).symm⟩
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]; exact hSupportedEqBy

end Core

section Line
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem lieAlgebraIff_2 (x : 𝔤) : LieAlgebra.IsRegular ℂ x ↔
    (LieAlgebra.ad ℂ 𝔤 x).charpoly.coeff (LieAlgebra.rank ℂ 𝔤) ≠ 0 := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank]
  have hle := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℂ x
  constructor
  · intro h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  · intro h
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero h) hle

theorem evalEqLieAlgebra (a d : 𝔤) (k : ℕ) : ∃ q : Polynomial ℂ, ∀ τ : ℂ,
    q.eval τ = (LieAlgebra.ad ℂ 𝔤 (τ • d + a)).charpoly.coeff k := by
  classical
  let b := Module.finBasis ℂ 𝔤
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 a)
  let D := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 d)
  let MX : Matrix (Fin (Module.finrank ℂ 𝔤)) (Fin (Module.finrank ℂ 𝔤)) (Polynomial ℂ) :=
    A.map (Polynomial.C (R := ℂ)) + (Polynomial.X : Polynomial ℂ) • D.map (Polynomial.C (R := ℂ))
  refine ⟨MX.charpoly.coeff k, fun τ => ?_⟩
  have h1 : MX.map (Polynomial.evalRingHom τ) =
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) := by
    rw [map_add, map_smul, map_add (LinearMap.toMatrix b b), map_smul]
    ext i j
    simp [MX, A, D]
    ring
  rw [← LinearMap.charpoly_toMatrix (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) b, ← h1, Matrix.charpoly_map,
    Polynomial.coeff_map]
  rfl

theorem lieAlgebraMemN (a b : 𝔤) (hb : LieAlgebra.IsRegular ℂ b)
    (N : Set (Fin (Module.finrank ℂ 𝔤) → ℂ)) (hN : N ∈ nhds (finrankInProof_15 a)) :
    ∃ τ : ℂ, LieAlgebra.IsRegular ℂ (τ • (b - a) + a) ∧ finrankInProof_15 (τ • (b - a) + a) ∈ N := by
  obtain ⟨q, hqe⟩ := evalEqLieAlgebra a (b - a) (LieAlgebra.rank ℂ 𝔤)
  have hq1Impl : q.eval 1 ≠ 0 := by
    rw [hqe, one_smul, sub_add_cancel]; exact (lieAlgebraIff_2 b).mp hb
  have hq : q ≠ 0 := by intro h; rw [h] at hq1Impl; simp at hq1Impl
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have hcont : Continuous fun τ : ℂ => finrankInProof_15 a + τ • (finrankInProof_15 b - finrankInProof_15 a) := by fun_prop
  have h1 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, finrankInProof_15 a + τ • (finrankInProof_15 b - finrankInProof_15 a) ∈ N := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hN
  have h2 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ∉ {x | q.IsRoot x} \ {0} := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hfin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, hAlgebraMapMemIdentity, hAevalEqAlgebraMap_5, inlInProof_57⟩ := (h1.and (h2.and h3)).exists
  refine ⟨τ, ?_, ?_⟩
  · rw [lieAlgebraIff_2, ← hqe]
    intro h; exact hAevalEqAlgebraMap_5 ⟨h, inlInProof_57⟩
  · have : finrankInProof_15 (τ • (b - a) + a) = finrankInProof_15 a + τ • (finrankInProof_15 b - finrankInProof_15 a) := by
      rw [map_add, map_smul, map_sub, add_comm]
    rw [this]; exact hAlgebraMapMemIdentity

theorem uMembership_16 [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (u : 𝔤)
    (hu : LieAlgebra.IsRegular ℂ u) : u ∈ binaryPolynomial_30 H := by
  have hrefl : IsNilpotentLieAlgebraCondition (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  have hinj := (finrankInProof_15 (𝔤 := 𝔤)).injective
  have hA1 : ∀ v, v ∈ binaryPolynomial_30 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (finrankInProof_15 v), ∀ v', finrankInProof_15 v' = p' → v' ∈ binaryPolynomial_30 H := by
    intro v hvImpl hr
    refine Filter.mem_of_superset (finrankMemNhds_2 H v hvImpl (lieSubalgebraEngel_2 v hr)) ?_
    rintro _ ⟨v'', hv'', rfl⟩ v' hv'
    rw [hinj hv']; exact hv''
  have hA2 : ∀ v, v ∉ binaryPolynomial_30 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (finrankInProof_15 v), ∀ v', finrankInProof_15 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ binaryPolynomial_30 H := by
    intro v hvImpl hr
    haveI hL := lieSubalgebraEngel_2 v hr
    refine Filter.mem_of_superset (finrankMemNhds_2 (LieSubalgebra.engel ℂ v) v
      ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ v⟩ hL) ?_
    rintro _ ⟨v'', ⟨σ, hσ, supportedInProof⟩, rfl⟩ v' hv' hr' ⟨ψ, hψ, incInProof_2⟩
    have he : v' = v'' := hinj hv'
    subst he
    have hc' := lieSubalgebraEngel_2 v' hr'
    have h1 : σ.symm v ∈ LieSubalgebra.engel ℂ v' :=
      (lieSubalgebraIff_2 (LieSubalgebra.engel ℂ v) σ v' supportedInProof hc' _).mpr
        (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ v)
    have h2 : ψ (σ.symm v) ∈ H := (lieSubalgebraIff_2 H ψ v' incInProof_2 hc' _).mp h1
    exact hvImpl ⟨σ.symm.trans ψ, memAppendElim (lieEquivNilCons hσ) hψ, h2⟩
  obtain ⟨h0, listHeightLog, hreg⟩ := lieModuleWeight_2 𝔤 H
  have hc0 : (LieSubalgebra.engel ℂ h0).IsCartanSubalgebra := by rw [hreg]; infer_instance
  obtain ⟨mvPowerSeriesConstantCoeff_5, hr1, hm1⟩ := lieAlgebraMemN h0 u hu _ (finrankMemNhds_2 H h0 ⟨LieEquiv.refl, hrefl, listHeightLog⟩ hc0)
  set h1 := mvPowerSeriesConstantCoeff_5 • (u - h0) + h0
  have hh1Impl : h1 ∈ binaryPolynomial_30 H := by obtain ⟨v, hvImpl, hveq⟩ := hm1; rw [← hinj hveq]; exact hvImpl
  by_contra hnot
  obtain ⟨q, hqe⟩ := evalEqLieAlgebra h1 (u - h1) (LieAlgebra.rank ℂ 𝔤)
  have hq1Impl : q.eval 1 ≠ 0 := by
    rw [hqe, one_smul, sub_add_cancel]; exact (lieAlgebraIff_2 u).mp hu
  have hq : q ≠ 0 := by intro h; rw [h] at hq1Impl; simp at hq1Impl
  have hLieAlgebraIdentity : ∀ τ, ¬ q.IsRoot τ → LieAlgebra.IsRegular ℂ (τ • (u - h1) + h1) := fun τ h => by
    rw [lieAlgebraIff_2, ← hqe]; exact h
  have hℓ : ∀ τ : ℂ, finrankInProof_15 (τ • (u - h1) + h1) = finrankInProof_15 h1 + τ • (finrankInProof_15 u - finrankInProof_15 h1) :=
    fun τ => by rw [map_add, map_smul, map_sub, add_comm]
  have hcont : Continuous fun τ : ℂ => finrankInProof_15 (τ • (u - h1) + h1) := by
    simp_rw [hℓ]; fun_prop
  have hT : IsPreconnected ({τ | q.IsRoot τ}ᶜ : Set ℂ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Polynomial.finite_setOfPred_isRoot hq).countable
      ).isConnected.isPreconnected
  let A1 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', finrankInProof_15 v' = p' → v' ∈ binaryPolynomial_30 H}
  let A2 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', finrankInProof_15 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ binaryPolynomial_30 H}
  have hO1 : IsOpen ((fun τ : ℂ => finrankInProof_15 (τ • (u - h1) + h1)) ⁻¹' A1) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hO2 : IsOpen ((fun τ : ℂ => finrankInProof_15 (τ • (u - h1) + h1)) ⁻¹' A2) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hcover : {τ | q.IsRoot τ}ᶜ ⊆ (fun τ : ℂ => finrankInProof_15 (τ • (u - h1) + h1)) ⁻¹' A1 ∪
      (fun τ : ℂ => finrankInProof_15 (τ • (u - h1) + h1)) ⁻¹' A2 := by
    intro τ hτ
    by_cases hvImpl : τ • (u - h1) + h1 ∈ binaryPolynomial_30 H
    · exact Or.inl (hA1 _ hvImpl (hLieAlgebraIdentity τ hτ))
    · exact Or.inr (hA2 _ hvImpl (hLieAlgebraIdentity τ hτ))
  have hne1 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => finrankInProof_15 (τ • (u - h1) + h1)) ⁻¹' A1).Nonempty := by
    have hSpaceEqMemBallSelf : ¬ q.IsRoot 0 := by
      intro h
      rw [Polynomial.IsRoot, hqe, zero_smul, zero_add] at h
      exact ((lieAlgebraIff_2 h1).mp hr1) h
    refine ⟨0, hSpaceEqMemBallSelf, ?_⟩
    show (finrankInProof_15 ((0 : ℂ) • (u - h1) + h1)) ∈ A1
    rw [zero_smul, zero_add]
    exact hA1 _ hh1Impl hr1
  have hne2 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => finrankInProof_15 (τ • (u - h1) + h1)) ⁻¹' A2).Nonempty := by
    refine ⟨1, fun h => hq1Impl h, ?_⟩
    show (finrankInProof_15 ((1 : ℂ) • (u - h1) + h1)) ∈ A2
    rw [one_smul, sub_add_cancel]
    exact hA2 _ hnot hu
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hT _ _ hO1 hO2 hcover hne1 hne2
  have hr := hLieAlgebraIdentity τ hτ
  exact (hτ2.self_of_nhds _ rfl hr) (hτ1.self_of_nhds _ rfl)

end Line

theorem hreflLieEquiv : LieRingLieAlgebraCondition_7 := by
  intro 𝔤 _ _ _ _ H _ y hK
  have hrefl : IsNilpotentLieAlgebraCondition (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  haveI := hK
  have hN := finrankMemNhds_2 (LieSubalgebra.engel ℂ y) y ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ y⟩ hK
  obtain ⟨b, hb⟩ := LieAlgebra.exists_isRegular ℂ 𝔤
  obtain ⟨τ, hr, hm⟩ := lieAlgebraMemN y b hb _ hN
  obtain ⟨v, ⟨σ, hσ, supportedInProof⟩, hveq⟩ := hm
  have hvImpl : v = τ • (b - y) + y := finrankInProof_15.injective hveq
  subst hvImpl
  obtain ⟨ψ, hψ, incInProof_2⟩ := uMembership_16 H _ hr
  have hc' := lieSubalgebraEngel_2 _ hr
  have h1 : σ.symm y ∈ LieSubalgebra.engel ℂ (τ • (b - y) + y) :=
    (lieSubalgebraIff_2 (LieSubalgebra.engel ℂ y) σ _ supportedInProof hc' _).mpr
      (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ y)
  have h2 : ψ (σ.symm y) ∈ H := (lieSubalgebraIff_2 H ψ _ incInProof_2 hc' _).mp h1
  obtain ⟨w, hw, hweqImpl⟩ := memAppendElim (lieEquivNilCons hσ) hψ
  refine ⟨w, hw, ?_⟩
  rw [← prodIdentity_120 w hw, ← hweqImpl]
  exact h2

theorem binaryPolynomial_4 : NumberFieldValuationSubringCondition := binaryPolynomial_54 hreflLieEquiv

end PureShimura.BinaryPolynomialImpl
