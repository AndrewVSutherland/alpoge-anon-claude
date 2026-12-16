import Mathlib
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv DimFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff algebraicIndependentEqZero MvPolynomialIsHomogeneousCondition_4)

theorem hNMulPosGt_3 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : PrimeValuationSubringCondition P) (hQ : PrimeValuationSubringCondition Q) :
    PrimeValuationSubringCondition fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem hVInProof_61 {P Q : ∀ p, valuationSubringInProof p → Prop} (hP : expAevalIdentity P) (h : ∀ p v, P p v → Q p v) : expAevalIdentity Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem hVGt {P Q : ∀ p, valuationSubringInProof p → Prop} (hP : expAevalIdentity P) (hQ : expAevalIdentity Q) : expAevalIdentity fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := hNMulPosGt_3 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem hKHaveIGt_2 {P Q : ∀ p, valuationSubringInProof p → Prop} (hP : FiniteDimensionalValuationSubring P) (hQ : FiniteDimensionalValuationSubring Q) : FiniteDimensionalValuationSubring fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, hVInProof_61 (hVGt hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact fun a ha => hs a (le_sup_left (a := K) ha)
  · exact fun a ha => hs a (le_sup_right (a := K) ha)

theorem subMembershipBound_5 {D : Dt} (a b : ℕ) : D.subMembership (a * b) ≤ D.subMembership b :=
  Subgroup.closure_mono fun γ hγ => ⟨hγ.1, fun i j => Dvd.dvd.trans ⟨(a : ℤ), by push_cast; ring⟩ (hγ.2 i j)⟩

theorem mulPosDenEqOneIff {D : Dt} {d e : ℕ} {α : FlipCondition D.n ℚ} (h : DenEqvCondition D D d α) (he : 0 < e) : DenEqvCondition D D (d * e) α := by
  obtain ⟨hd, hH, β, hβ, h1, h2, hden⟩ := h
  refine ⟨Nat.mul_pos hd he, hH, β, hβ, h1, h2, fun i j => ⟨?_, ?_⟩⟩
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).1
    rw [show ((d * e : ℕ) : ℚ) * α i j = ((e * ((d : ℚ) * α i j).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).2
    rw [show ((d * e : ℕ) : ℚ) * β j i = ((e * ((d : ℚ) * β j i).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _

theorem matrixSmulApply_4 {p : ℕ} {v : valuationSubringInProof p} {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {h : MatrixMvPolynomialCondition D.n ℂ} {δ : FlipCondition D.n ℚ} {m₀ : ℕ}
    (ht : DimFinrankCondition v 𝔱 (3 * m₀) h δ) : DimFinrankCondition v 𝔱 3 h δ := by
  obtain ⟨h1, h2, ⟨k, A, hA⟩, h4⟩ := ht
  refine ⟨h1, h2, ⟨k, (m₀ : ℤ) • A, ?_⟩, h4⟩
  rw [hA]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

theorem eqvInProof_36 {n r j : ℕ} {α : FlipCondition n ℚ} (h : Eqv r 3 α 1) : Eqv (r ^ (j + 1)) 3 α 1 := by
  obtain ⟨k, B, hB⟩ := h
  refine ⟨k, (r : ℤ) ^ (j * k) • B, ?_⟩
  ext a b
  have h := congrFun (congrFun hB a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  rw [← pow_mul, show (j + 1) * k = j * k + k by ring, pow_add, mul_assoc, h]
  ring

theorem valuationSubringInProof_40 : FullConditionMatrixCondition := by
  intro hfInProof_10 secInProof_4 matInProof_17 matInProof_14 leAddOfNonnegLeft matInProof_11 injectiveAlgebraMap_25 matInProof_8 secInProof_5 matInProof_10 matInProof_12 matInProof_13 matInProof_18 conjInProof_28 S hS
  intro D 𝔱 T o m x containsSpecialLinearLog hIs hxQ m₀ hm₀
  have h0 : (0 : ℕ) < 3 := by norm_num
  have formHeightCoeff : valuationSubringInProof_8 (S.C D) (o.pr x) 𝔱 := matInProof_10 D (S.C D) (o.pr x) 𝔱 ⟨S⟩ containsSpecialLinearLog
  have hElimIdentity_16 := conjInProof_28 S hS D (o.pr x) 𝔱 containsSpecialLinearLog m₀ hm₀
  have hDvdRflIdentity_3 := matInProof_13 S hS D (o.pr x) 𝔱 3 T o m containsSpecialLinearLog h0 dvd_rfl hIs
  obtain ⟨r, -, hr, hHV_52, hMatrixZModEqZMod, hDr⟩ := matInProof_11.2 _ (hKHaveIGt_2 hElimIdentity_16.2 hDvdRflIdentity_3) (3 * m₀) (by positivity)
  have hrM : ¬ r ∣ 3 := fun e => hHV_52 (e.mul_right _)
  have hDvdRflIdentity := matInProof_14 D (S.C D) 3 T o m h0 dvd_rfl hIs (o.pr x) 𝔱 r containsSpecialLinearLog formHeightCoeff hr hrM hDr
  have hG := (leAddOfNonnegLeft D (S.C D) 3 T o m h0 dvd_rfl hIs).2
  have hL := secInProof_5 D (S.C D) 3 T o m h0 dvd_rfl hIs
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hK := matInProof_12 D (S.C D) 3 T o m h0 dvd_rfl hIs
  have hE := matInProof_18 S hS D (o.pr x) 𝔱 3 T o m containsSpecialLinearLog h0 dvd_rfl hIs
  have extraInProof : expAevalIdentity fun p v => ∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v (S.C D) y → MvPolynomialIsHomogeneousCondition_4 v (S.C D) (algebraicIndependentEqZero α y) := by
    obtain ⟨N₀, hN₀, hA⟩ := hS D D
    exact ⟨N₀, hN₀, fun p hp hd V _ h => (hA p hp hd ⟨V, h⟩).2.1⟩
  have hEvalGtElim : expAevalIdentity fun p v => m.Pt v.V x := by
    obtain ⟨N, hN, h⟩ := (hfInProof_10 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have hNeInProof : expAevalIdentity fun p (_ : valuationSubringInProof p) => p ≠ r :=
    ⟨r, hr.pos, fun p _ hd _ _ _ e => hd (e ▸ dvd_rfl)⟩
  obtain ⟨K, hKf, hR⟩ := hKHaveIGt_2 hMatrixZModEqZMod (hKHaveIGt_2 hDvdRflIdentity (hKHaveIGt_2 hE hDr))
  obtain ⟨N, hN, hallImpl⟩ := hVGt hR (hVGt hElimIdentity_16.1 (hVGt hG
    (hVGt hL.2.1 (hVGt hK (hVGt extraInProof (hVGt hEvalGtElim hNeInProof))))))
  refine ⟨r, N, K, hr, hHV_52, hN, hKf, fun p hp coprimeCard v => ?_⟩
  obtain ⟨hValueEqZero_16, hunr, ⟨hgd, hSubfieldIdentity_6, -⟩, hl2Impl, hkp, halImpl, hptImpl, hpr⟩ := hallImpl p hp coprimeCard v.V v.lt v.lt
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := hValueEqZero_16 h1
  have submoduleMatrix_214 : PrimrecPrimrecRelCondition v (o.pr x) 𝔱 δ' := matrixSmulApply_4 hS2.mulEqPow_2
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := submoduleMatrix_214.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (secInProof_4 T m v.V p hgd x).1 hptImpl
  obtain ⟨s, Φ, hbasisInr, -⟩ := hb δ x I τ submoduleMatrix_214 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, hbasisInr⟩, ?_⟩⟩
  · intro M' A hM' hMInProof_4 hlev
    obtain ⟨A', hA', basisInProof_18, -⟩ := hl2Impl M' 0 hM'
    refine matInProof_17 T m v.V p hgd A A' basisInProof_18 (he M' 0 A' hM' hA') (fun g hg => ?_) hMInProof_4
    obtain ⟨γ, hγ, hCardLeG_3⟩ := (hA' g).1 hg
    exact hlev g γ (subMembershipBound_5 3 M' hγ.1) hCardLeG_3
  · intro d g hd hLinearMapEqInfEqRight
    exact (hkp halImpl d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g hLinearMapEqInfEqRight g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := halImpl d _ _ hdk ((hSubfieldIdentity_6 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (hSubfieldIdentity_6 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl hptImpl⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 (Ne.symm hpr)), ?_, eqvInProof_36 hq⟩
    rw [pow_succ]
    exact mulPosDenEqOneIff hj hr.pos

end PureShimura.HeckeFrobenius
