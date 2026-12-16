import P.SpecialClosureComplexity.AdicRootDecompositions.SubmoduleExt
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section hV1InProof_4
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}
end hV1InProof_4
section hV1InProof_3
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
end hV1InProof_3
section hV1InProof_6
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {x : MatrixMvPolynomialCondition n K} {π : ℤ → FlipCondition n K}
end hV1InProof_6
section hV1InProof_10
variable {l : ℕ} [Fact l.Prime]
end hV1InProof_10
section hV1InProof
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {x : MatrixMvPolynomialCondition n ℚ_[l]} {π : ℤ → FlipCondition n ℚ_[l]}
end hV1InProof
section hV1InProof_9
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
end hV1InProof_9
section hV1InProof_5
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {x : MatrixMvPolynomialCondition n ℚ_[l]} {π : ℤ → FlipCondition n ℚ_[l]}
end hV1InProof_5
section hV1InProof_8
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
end hV1InProof_8
section hV1InProof_2
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {x : MatrixMvPolynomialCondition n ℚ_[l]} {π : ℤ → FlipCondition n ℚ_[l]}
end hV1InProof_2
section hV1InProof_7
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]
variable [CharZero K]
end hV1InProof_7
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.EncArrTopEncData} {i : ℕ} (submoduleExt prodMapInProof : ℕ) [PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 ((submoduleExt + 1) * prodMapInProof + ((submoduleExt + 1) * prodMapInProof + (submoduleExt + 1)))) i] :
    PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_5 submoduleExt prodMapInProof)) i := subringInProof_193 (b := (submoduleExt + 1) * prodMapInProof + ((submoduleExt + 1) * prodMapInProof + (submoduleExt + 1))) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.EncArrTopEncData} {i : ℕ} (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) [PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 ((RangeStepCondition_2 + (submoduleExt + 1)) * prodMapInProof + (RangeStepCondition_2 + (submoduleExt + 1)))) i] :
    PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof)) i := subringInProof_193 (b := (RangeStepCondition_2 + (submoduleExt + 1)) * prodMapInProof + (RangeStepCondition_2 + (submoduleExt + 1))) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.EncArrTopEncData} {i : ℕ} (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) [PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_5 submoduleExt prodMapInProof + (submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof + 1))) i] :
    PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof)) i := subringInProof_193 (b := submoduleExt_5 submoduleExt prodMapInProof + (submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof + 1)) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.EncArrTopEncData} {i : ℕ} (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) [PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof * prodMapInProof + submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof)) i] :
    PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof)) i := subringInProof_193 (b := submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof * prodMapInProof + submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.EncArrTopEncData} {i : ℕ} (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) [PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof * prodMapInProof + submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof)) i] :
    PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof)) i := subringInProof_193 (b := submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof * prodMapInProof + submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.EncArrTopEncData} {i : ℕ} (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) [PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof + submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof + submoduleExt_5 submoduleExt prodMapInProof)) i] :
    PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof)) i := subringInProof_193 (b := submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof + submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof + submoduleExt_5 submoduleExt prodMapInProof) le_rfl
theorem matrixMembershipSubmoduleExt [PureShimuraBounds.T.Sc] (matrixMembership : T.FinrankValuationConditionCondition) (fb : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_2) (subgroupZMod_15 : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_4) (xIdentity_6 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_34 := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := matrixMembership c
  obtain ⟨submoduleExt, hCF⟩ := fb c
  obtain ⟨prodMapInProof, hCUImpl⟩ := subgroupZMod_15 c
  obtain ⟨etaleCoordinates, hCE⟩ := xIdentity_6 c
  refine ⟨0, fun C _ => ⟨4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2 + submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg hgeImpl hκ
  obtain ⟨T, argumentInProof⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, argumentInProof] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← argumentInProof]; exact d.tt.2.2
  have realInProof_49 : T ∈ G L ℚ_[l] := by rw [← argumentInProof, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, hbdImpl⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have hok : SubringLamCondition L (subIffIdeal l) c b := by rw [← hbdImpl]; exact d.ok.1
  have hb1 : 1 ≤ b := oneLeB_2 L (subIffIdeal l) hok
  have hb0Impl : 0 ≤ b := zero_le_one.trans hb1
  have hl1Impl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.powMemIdeal.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.cardIdentityEqZero
  have hc2Impl : 2 ≤ c := by have := hok.1; omega
  have hZc : Zd L c d.x := unfoldEqTopIff_4 hZ2 hc2Impl
  have hxb : subringInProof (subIffIdeal l) b d.x := by rw [← hbdImpl]; exact d.valuationLePow.1 d.x (by simp)
  have hMatrix_7 : ∀ j : ℤ, ∃ π : FlipCondition n ℚ_[l], matrixInProof_25 (subIffIdeal l) (b ^ RangeStepCondition_2) π ∧
      ∀ i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, hSubring_6, hπ⟩ := inclInProof_2 n L ℚ_[l] (subIffIdeal l) b hok d.x hZc hxb {j}
    refine ⟨π, hSubring_6, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π matrixInProof_956 hπ using hMatrix_7
  have hB0 : 0 ≤ b ^ RangeStepCondition_2 := pow_nonneg hb0Impl RangeStepCondition_2
  have hx0 : d.x ∈ wt L d.x 0 := by rw [iffEndMemEigenspaceIff_3, PureShimura.L.valueEqZero_5]; simp
  have hEvalGtInl : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have hHV1_3 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← hEvalGtInl]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hCast : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.powMemIdeal.2.2 d.x hex).1
  have hTe : d.e * T.1 = T.1 * d.e := aEqB_34 hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (mulVecMulVecMulVecSmulMem_7 hCast hy)]
  have hMulEqCommute_2 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right hTe).eq
  have hMvPolynomialIdentity_66 : k ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have hKMembership_2 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hMvPolynomialIdentity_66).1
  obtain ⟨⟨hk1Impl, hMulNonneg⟩, ⟨hk1', -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hMvPolynomialIdentity_66).2
  have realInProof_40 : (k : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have castHomIdentity : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 realInProof_40 _ (by simp)
  have hMulEqCommute : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right castHomIdentity).eq
  have hkH : PureShimura.L.MvPolynomialIsHomogeneousCondition L k.1 := hKMembership_2.1.1
  have hHV1_4 : PureShimura.L.MvPolynomialIsHomogeneousCondition L (k⁻¹).1 := hKMembership_2.1.2
  have hPowEqBy_40 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ lBound_14)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, hgeImpl]
  have hHBSubmoduleIdentity : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (mulVecMulVecEq_3 castHomIdentity (mulVecMulVecEq_3 hTe hz))]
  have hκ' : T⁻¹ * g * k * T ∈ mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨hOneStrictBound_3, -⟩, ⟨hLeMaxRightIdentity, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, hDerivBound⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have hMonotoneEqMono : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← hDerivBound]; exact linearMapIff_5 he
  have hVs : Lie.Sub L V := by rw [← hDerivBound]; exact lieSub_9 he fun a ha => (ty.powMemIdeal.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← hDerivBound]; exact aEqZero_22 he fun a ha => (ty.powMemIdeal.2.2 a ha).2
  have hxV : d.x ∈ V := (hMonotoneEqMono _).2 hex
  by_cases hsmImpl : a ≤ (submoduleExt + 2 * RangeStepCondition_2) * β
  · have hs := btMatrix hZ2 hπ hB0 matrixInProof_956 hT hk1Impl hk1'
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2) ≤
        (l : ℝ) ^ ((4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2 + submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof) * β) := by
      rw [hz, ← hbdImpl, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ lBound_14 (by nlinarith [hsmImpl, Nat.zero_le (submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof * β)])
    exact ⟨matrixInProof_535 hs.1 hle, matrixInProof_535 hs.2 hle⟩
  have hlg : (submoduleExt + 2 * RangeStepCondition_2) * β < a := not_le.1 hsmImpl
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ RangeStepCondition_2 * b ^ RangeStepCondition_2) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have hbbImpl : b ^ submoduleExt * (b ^ RangeStepCondition_2 * b ^ RangeStepCondition_2) = (l : ℝ) ^ ((submoduleExt + 2 * RangeStepCondition_2) * β) := by
    rw [← hbdImpl, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ submoduleExt * r < 1 := by
    have e1 : b ^ submoduleExt * r = (l : ℝ) ^ ((submoduleExt + 2 * RangeStepCondition_2) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← hbbImpl, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hl1Impl hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have hHV1_2 : k.1 *ᵥ d.x ∈ V := (hMonotoneEqMono _).2 (mulVecMulVecEq_3 castHomIdentity hex)
  have hPowEqPowAdd : Zd L c (k.1 *ᵥ d.x) := unfoldIcc hkH hZc
  have hSubringEqBy_4 : subringInProof (subIffIdeal l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := hMulNonneg.inlIdentity hxb (abs_nonneg _) hb0Impl
    rw [sub_mulVec, one_mulVec] at h1
    exact subringInProof_228 h1 (mul_le_of_le_one_left hb0Impl hPowEqBy_40)
  have hkkImpl : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [hHBSubmoduleIdentity _ (mulVecMulVecEq_3 hMulEqCommute_2 ((hMonotoneEqMono z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have hVLeK : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (hMonotoneEqMono _).2 (mulVecMulVecEq_3 hMulEqCommute ((hMonotoneEqMono z).1 hz))
  have hMulVecMulVecIdentity_2 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := comapMulVecLinMem_3 hHV1_4 hz; rwa [hMulVecMulVecIdentity_2] at this
  have valuationAlgebraMap_5 : ∀ i, CondSuccCondition (subIffIdeal l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrankBound_45 (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(hMonotoneEqMono _).2 (mulVecMulVecEq_3 castHomIdentity ((hMonotoneEqMono y).1 (Submodule.mem_inf.1 hy).1)), comapMulVecLinMem_3 hkH (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := submoduleMemInf_5 hZ2 hπ hB0 matrixInProof_956 hT hOneStrictBound_3 hkkImpl hk1' hVLeK hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (subIffIdeal l) b hok V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc hPowEqPowAdd hHV1_2 hSubringEqBy_4 hρ valuationAlgebraMap_5
  have hIfPosIdentity : b ≤ b ^ (submoduleExt + 1) := le_self_pow₀ hb1 (by omega)
  have kInProof : 0 ≤ b ^ submoduleExt * r := mul_nonneg (pow_nonneg hb0Impl _) hr0
  have boundedDegree_142 : b ^ submoduleExt * r ≤ b ^ (submoduleExt + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have isNilpotentInProof_22 : Zd L c (-d.x) := unfoldEqTopIff hZc
  have hSubringIdentity_24 : subringInProof (subIffIdeal l) b (-d.x) := subringInProof_308 hxb
  have hNegMemIdentity_2 : -d.x ∈ V := V.neg_mem hxV
  have extInProof := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ (submoduleExt + 1)) (mulLeMulOfNonnegRight_5 hok hIfPosIdentity) V d.x (b ^ submoduleExt * r) hZc
    (subringInProof_228 hxb hIfPosIdentity) hVs hxV kInProof boundedDegree_142).2
  obtain ⟨hHV1_16, hubImpl, hUnitsIdentity, huV, hHV1_15, -⟩ := extInProof u hu
  obtain ⟨-, hContinuousAtDistinct, -, -, -, -⟩ := extInProof u⁻¹ hUnitsIdentity
  rw [← pow_succ] at hu'
  have hSubmoduleBound_4 := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ (submoduleExt + 1)) (mulLeMulOfNonnegRight_5 hok hIfPosIdentity) V (-d.x) (b ^ (submoduleExt + 1)) isNilpotentInProof_22
    (subringInProof_228 hSubringIdentity_24 hIfPosIdentity) hVs hNegMemIdentity_2 (pow_nonneg hb0Impl _) le_rfl).2
  obtain ⟨hHu_6, hHu_8, hHu_5, hMemUnionLeft_10, -, -⟩ := hSubmoduleBound_4 u' hu'
  obtain ⟨-, hHV1_9, -, -, -, -⟩ := hSubmoduleBound_4 u'⁻¹ hHu_5
  have hu1 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof)) u.1 := matrixInProof_574 (matrixInProof_535 hubImpl (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hb0Impl _) _) hρ.le)) (one_le_pow₀ hb1)
  have hPlaceIdentity_3 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof)) (u⁻¹).1 := matrixInProof_574 (matrixInProof_535 hContinuousAtDistinct (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hb0Impl _) _) hρ.le)) (one_le_pow₀ hb1)
  have hAlgOfSizeIdentity_2 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof + (submoduleExt + 1))) u'.1 :=
    matrixInProof_574 (by rw [← powIdentity_420 b (submoduleExt + 1) prodMapInProof]; exact hHu_8) (one_le_pow₀ hb1)
  have hMatrixIdentity_96 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof + (submoduleExt + 1))) (u'⁻¹).1 :=
    matrixInProof_574 (by rw [← powIdentity_420 b (submoduleExt + 1) prodMapInProof]; exact hHV1_9) (one_le_pow₀ hb1)
  have hk0Impl : matrixInProof_25 (subIffIdeal l) (b ^ 0) k.1 := by rw [pow_zero]; exact hk1Impl
  have hMatrixIdentity_3 : matrixInProof_25 (subIffIdeal l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact hk1'
  obtain ⟨m, hmdImpl⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have hIdealIdentityNotMem := (hCE n L ℚ_[l] (subIffIdeal l) b hok).1
  have realInProof_59 : m ∈ G L ℚ_[l] := by rw [hmdImpl]; exact mul_mem (inv_mem (mul_mem (hIdealIdentityNotMem hHV1_16) (hIdealIdentityNotMem hHu_6))) hKMembership_2
  have hCastRingHomNeMapZero : PureShimura.L.MvPolynomialIsHomogeneousCondition L m.1 := realInProof_59.1.1
  have hmxImpl : m.1 *ᵥ d.x = d.x := by
    rw [hmdImpl, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (aEqB_34 hZ2 fun i _ y hy => by
    have subringIdentity_57 : m.1 *ᵥ y ∈ wt L d.x i := by have := mulVecMulVecMulVecSmulMem_6 hCastRingHomNeMapZero hy; rwa [hmxImpl] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ subringIdentity_57, mulVec_smul])
  have hk' : k = u * u' * m := by rw [hmdImpl, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [hmdImpl]; group
  have hm1 : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_5 submoduleExt prodMapInProof) m.1 := by
    rw [hmdImpl, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact matrixInProof_596 hb1 (le_of_eq (by unfold submoduleExt_5; ring))
      (matrixInProof_664 hb0Impl (matrixInProof_664 hb0Impl hMatrixIdentity_96 hPlaceIdentity_3) hk0Impl)
  have hMatrixEqBy_26 : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_5 submoduleExt prodMapInProof) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact matrixInProof_596 hb1 (le_of_eq (by unfold submoduleExt_5; ring))
      (matrixInProof_664 hb0Impl hMatrixIdentity_3 (matrixInProof_664 hb0Impl hu1 hAlgOfSizeIdentity_2))
  have hHV1_5 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hVLeK _ (vMembership_20 huV (vMembership_20 hMemUnionLeft_10 hy))
  have hexc := (hCE n L ℚ_[l] (subIffIdeal l) b hok).2.1
  have hHV1_6 : PureShimura.L.MvPolynomialIsHomogeneousCondition L (T⁻¹).1 := realInProof_49.1.2
  have hHV1_7 : ∀ (h : MatrixMvPolynomialCondition n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(hMonotoneEqMono _).2 (mulVecMulVecEq_3 hMulEqCommute_2 ((hMonotoneEqMono y).1 (Submodule.mem_inf.1 hy).1)),
      by have := comapMulVecLinMem_3 hHV1_6 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have hMulVecNegIdentity : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, hHV1_3]
  have hU' : subfieldInProof_2 L (subIffIdeal l) c V (-d.x) (b ^ (RangeStepCondition_2 + (submoduleExt + 1))) (T⁻¹ * u' * T) := by
    have := subfieldInProof_105 (P := T⁻¹) (r' := b ^ (RangeStepCondition_2 + (submoduleExt + 1))) hexc hHV1_6 (by rw [neg_neg]; exact hHV1_7 d.x (-1) hHV1_3)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact subringInProof_219 hZ2 hπ hB0 matrixInProof_956 hT
          (iSupMonoLe_2 L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg hb0Impl _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have htbImpl := matrixInProof_649 hZ2 hπ hB0 matrixInProof_956 hT
  have hU : subfieldInProof_2 L (subIffIdeal l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2 * (b ^ submoduleExt * r)) (T⁻¹ * u * T) := by
    have := subfieldInProof_105 (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2 * (b ^ submoduleExt * r)) hexc hHV1_6 (hHV1_7 (-d.x) (-1) hMulVecNegIdentity)
      (fun y _ hyr => htbImpl.2.inlIdentity hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) kInProof) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (RangeStepCondition_2 + (submoduleExt + 1)) := le_self_pow₀ hb1 (by omega)
  have hU2Impl := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ (RangeStepCondition_2 + (submoduleExt + 1))) (mulLeMulOfNonnegRight_5 hok hb2) V (-d.x) (b ^ (RangeStepCondition_2 + (submoduleExt + 1))) isNilpotentInProof_22
    (subringInProof_228 hSubringIdentity_24 hb2) hVs hNegMemIdentity_2 (pow_nonneg hb0Impl _) le_rfl).2
  obtain ⟨-, hChartIdentity_2, hHUInProof_2, -, -, -⟩ := hU2Impl _ hU'
  obtain ⟨-, hHV1_13, -, hHV1_14, -, -⟩ := hU2Impl _ hHUInProof_2
  have hV1 : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u' * T).1 :=
    matrixInProof_574 (by rw [submoduleExt_9, ← powIdentity_420]; exact hChartIdentity_2) (one_le_pow₀ hb1)
  have hV1' : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u' * T)⁻¹.1 :=
    matrixInProof_574 (by rw [submoduleExt_9, ← powIdentity_420]; exact hHV1_13) (one_le_pow₀ hb1)
  obtain ⟨sigmaInProof, hWLeD⟩ : ∃ sigmaInProof, sigmaInProof = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : subringInProof (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) sigmaInProof := by
    rw [hWLeD]; exact subringInProof_259 hb0Impl hMatrixEqBy_26 (subringInProof_259 hb0Impl hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ sigmaInProof = sigmaInProof := (hMonotoneEqMono _).1 (by rw [hWLeD]; exact hHV1_5 _ (vMembership_20 hHV1_14 hxV))
  have hUe : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ sigmaInProof := by
    rw [hHBSubmoduleIdentity sigmaInProof hwV, hWLeD]
    conv_lhs => rw [hUe]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have finiteIndexInProof_16 : b ≤ b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof := le_self_pow₀ hb1 (by unfold submoduleExt_6; positivity)
  have hSubringEqBy : subringInProof (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := hOneStrictBound_3.inlIdentity hwb zero_le_one (pow_nonneg hb0Impl _); rwa [one_mul] at this
  have hNeEqDistinct : subringInProof (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    subringInProof_246 hSubringEqBy (subringInProof_228 hxb finiteIndexInProof_16)
  have hLeRflIdentity_18 : d.x ∈ lo L (-d.x) 0 := leISupOfLeLe_5 le_rfl (by simpa using yMembership_15 hx0)
  have hMulEqSub_2 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, hHV1_3]; simp only [Units.val_mul, ← mulVec_mulVec, hEvalGtInl]
  have hMulEqBy_82 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [hMulEqSub_2]
    refine hHV1_7 (-d.x) (-1) hMulVecNegIdentity _ (Submodule.mem_inf.2 ⟨V.sub_mem (vMembership_20 huV hxV) hxV, ?_⟩)
    have := hHV1_15 0 d.x hLeRflIdentity_18; rwa [zero_sub] at this
  have hNormLeExp := hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) (mulLeMulOfNonnegRight_5 hok finiteIndexInProof_16) V d.x (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) hZc
    (subringInProof_228 hxb finiteIndexInProof_16) hVs hxV (pow_nonneg hb0Impl _) le_rfl
  obtain ⟨ũ, hAevalAeval_5, hHV1_8⟩ := hNormLeExp.1 _ hMulEqBy_82 hNeEqDistinct
  rw [powIdentity_420] at hAevalAeval_5
  have realInProof_35 : b ≤ b ^ submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof :=
    finiteIndexInProof_16.trans (pow_le_pow_right₀ hb1 (by unfold submoduleExt_11; exact Nat.le_add_left _ _))
  have naturalInProof_47 := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof) (mulLeMulOfNonnegRight_5 hok realInProof_35) V d.x (b ^ submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof) hZc
    (subringInProof_228 hxb realInProof_35) hVs hxV (pow_nonneg hb0Impl _) le_rfl).2
  obtain ⟨-, hHV1_11, hHV1_12, -, -, hHV1_17⟩ := naturalInProof_47 ũ hAevalAeval_5
  obtain ⟨-, hHV1_10, -, -, -, -⟩ := naturalInProof_47 ũ⁻¹ hHV1_12
  have hAddSubCancelIdentity : ũ = T⁻¹ * u * T := hHV1_17 _ _ hU (by rw [hHV1_8, add_sub_cancel])
  have hAddGt : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u * T).1 :=
    matrixInProof_574 (by rw [← hAddSubCancelIdentity, submoduleExt_8, ← powIdentity_420]; exact hHV1_11) (one_le_pow₀ hb1)
  have hUU' : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u * T)⁻¹.1 :=
    matrixInProof_574 (by rw [← hAddSubCancelIdentity, submoduleExt_8, ← powIdentity_420]; exact hHV1_10) (one_le_pow₀ hb1)
  have hfin : b ^ submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof ≤ (l : ℝ) ^ ((4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2 + submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof) * β) := by
    rw [← hbdImpl, ← pow_mul]
    exact pow_le_pow_right₀ lBound_14 (by nlinarith [Nat.zero_le ((4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2) * β)])
  rw [heq]
  refine ⟨matrixInProof_535 ?_ hfin, matrixInProof_535 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact matrixInProof_664 hb0Impl (matrixInProof_664 hb0Impl hAddGt hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact matrixInProof_596 hb1 (le_of_eq (by unfold submoduleExt_10; ring)) (matrixInProof_664 hb0Impl (matrixInProof_664 hb0Impl hMatrixEqBy_26 hV1') hUU')
end PureShimura.AdicIndexBounds
