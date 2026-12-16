import P.DiophantineApplications.TwoAdicResidueFields.MulLeOfLeOneRightLastc
import P.DiophantineApplications.TwoAdicResidueFields.DirEdge

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.EdgeEdgeTheory
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition Arithmetic.TwoAdicEighthPowers.LastcLtIffLtOfLeIffLeTheory

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem algebraMapEqOne_4 {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (ι c) = 1 :=
  mvPolynomialEqAeval_8 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, valueEqZero_15])
    (by rw [hu.2, normRightCongrRight])

theorem maxIdentity_243 (S : DualNumberInProof 2 K F D) {t : F} (ht : t ≠ 0) : logLeNatAbs (max 1 (S.finsuppStrictBound t)) = max 0 (logLeNatAbs (S.finsuppStrictBound t)) := by
  have matrixInProof_26 : S.finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.finsuppStrictBound t) 1 with h | h
  · rw [max_eq_left h, valueEqZero_15, max_eq_left (valueNonpos_10 matrixInProof_26 h)]
  · have := AlgEtaleCoordinatesCondition.powLePowLeftSuccLeSuccLe one_ne_zero matrixInProof_26 h
    rw [valueEqZero_15] at this
    rw [max_eq_right h, max_eq_right this]

theorem primrecSuccEqZero_62 (S : DualNumberInProof 2 K F D) (t : F) : primrecSucc (max 1 (S.finsuppStrictBound t)) = 0 := by
  rcases le_total (S.finsuppStrictBound t) 1 with h | h
  · rw [max_eq_left h, normRightCongrRight]
  · rw [max_eq_right h, S.hPrimrecSuccEqZero]

theorem maxBound_127 (S : DualNumberInProof 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : existsMatrixTrace S g t k ≤ 0) :
    S.finsuppStrictBound g ≤ max 1 (S.finsuppStrictBound t) ^ k := by
  have genIdentity : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have IntermediateFieldBaseSubmoduleSum : max 1 (S.finsuppStrictBound t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold existsMatrixTrace at h
  have l : logLeNatAbs (S.finsuppStrictBound g) ≤ logLeNatAbs (max 1 (S.finsuppStrictBound t) ^ k) := by rw [subEqCard_2 IntermediateFieldBaseSubmoduleSum, maxIdentity_243 S ht]; linarith
  refine (multiplicativeIff genIdentity (pow_ne_zero _ IntermediateFieldBaseSubmoduleSum)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [primrecSuccIdentity_2 IntermediateFieldBaseSubmoduleSum, primrecSuccEqZero_62, mul_zero, S.hPrimrecSuccEqZero]⟩

section famGt_13
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

theorem rMembership_17 {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / ι c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem famGt_13 (C : Complex 2 K F D base algebraMapIff) (core : Core C) (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound)
    (hs : IndepCondition D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : mvPolynomialInProof_3 (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {y0Impl y1Impl : F} (hy0 : y0Impl ∈ placeMax K (a 1) 3)
    (hy1 : y1Impl ∈ placeMax K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, natDegreeEqEval D a la i j ∈ base) (hyb : y0Impl ∈ base ∧ y1Impl ∈ base)
    (hT : ∀ δ, a 1 ∈ algebraMapIff δ ∧ (a 1)⁻¹ ∈ algebraMapIff δ ∧ ι (8 * κ / π) ∈ algebraMapIff δ ∧ (∀ i, a i ∈ algebraMapIff δ) ∧
      (∀ i j, natDegreeEqEval D a la i j ∈ algebraMapIff δ) ∧ (ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / ι la - y0Impl) / ι π ∈ algebraMapIff δ ∧
      (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π ∈ algebraMapIff δ) :
    ∃ θ < 0, AlgEtaleCoordinatesCondition.FamImpl C (fun δ => (ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / ι la - y0Impl) / ι π) (a 1) 3 θ ∧
      AlgEtaleCoordinatesCondition.FamImpl C (fun δ => (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π) (a 1) 3 θ := by
  have n := hs.bindEqAdd.ne
  have ht0Impl := n 1
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.bindEqAdd.atTopAlgebraMap 1 3 (by decide) (by
    rw [coordinateWronskian, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have boundedDegreePolynomial : ∀ z i, (C.S z).finsuppStrictBound (a i) ≤ max 1 ((C.S z).finsuppStrictBound (a 1)) := fun z i => by
    have := isLocallyConstantInProof C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (placeMaxMembership hs i)
      (fun x hx => valueNonpos_10 ((Valuation.ne_zero_iff _).2 (n i)) (oneBound_170 (C.S x) hx hs i)) z
    simpa using maxBound_127 (C.S z) 1 (n i) ht0Impl this
  have bp : ∀ z i j, (C.S z).finsuppStrictBound (natDegreeEqEval D a la i j) ≤ max 1 ((C.S z).finsuppStrictBound (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show natDegreeEqEval D a la i i = 0 by simp [natDegreeEqEval, coordinateWronskian]]; rw [Valuation.map_zero]; exact zero_le'
    have p0 : natDegreeEqEval D a la i j ≠ 0 := div_ne_zero (hs.bindEqAdd.atTopAlgebraMap j i (Ne.symm hij)) hla
    have := isLocallyConstantInProof C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (maxLeTotalMem hs i j)
      (fun x hx => valueNonpos_10 ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact maxBound_127 (C.S z) 2 p0 ht0Impl this
  have hValuationPlace : ∀ u : Valuation F Γ, PlaceImpl K u → u (ι κ) ≤ 1 := fun u hu => by
    have := placeMax.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have hMulMembership_6 : ∀ δ, (fun δ => (ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / ι la - y0Impl) / ι π) δ ∈ algebraMapIff δ ∧ a 1 ∈ algebraMapIff δ ∧
      (a 1)⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have hMulMembership_5 : ∀ δ, (fun δ => (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π) δ ∈ algebraMapIff δ ∧ a 1 ∈ algebraMapIff δ ∧
      (a 1)⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have hSubalgebraBase_2 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / ι la - y0Impl) / ι π) δ ∈ R := fun R hR δ hPowEqRpowPosOfPos => by
    have hm := divEqMulInvMulMemMem R δ hPowEqRpowPosOfPos (fun i => hR _ (hab i)) 3
    exact rMembership_17 (R.sub_mem (rMembership_17 (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have hSubalgebraBase : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π) δ ∈ R := fun R hR δ hPowEqRpowPosOfPos => by
    have hm := divEqMulInvMulMemMem R δ hPowEqRpowPosOfPos (fun i => hR _ (hab i)) 1
    show (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π ∈ R
    rw [show -(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) = -(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) * (a 1)⁻¹ / ι la by ring]
    exact rMembership_17 (R.sub_mem (rMembership_17 (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have hValuationPlace_3 : ∀ (δ : F → F) (u : Valuation F Γ), PlaceImpl K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / ι la - y0Impl) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨p3Impl, -⟩ := maxBound_51 hs δ u hu hδ
    show u ((ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / ι la - y0Impl) / ι π) ≤ _
    rw [map_div₀, algebraMapEqOne_4 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, algebraMapEqOne_4 hu hs.ne, div_one, u.map_mul]
    calc u (ι κ) * u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (hValuationPlace u hu) p3Impl
      _ = max 1 (u (a 1)) ^ 3 := by rw [algebraMapEqOne_4 hu hs.ne, one_mul, one_mul]
  have hValuationPlace_2 : ∀ (δ : F → F) (u : Valuation F Γ), PlaceImpl K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := maxBound_51 hs δ u hu hδ
    show u ((-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π) ≤ _
    rw [show -(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) = -(ι κ * (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1)) / ι la by ring]
    rw [map_div₀, algebraMapEqOne_4 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, algebraMapEqOne_4 hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u (ι κ) * u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (hValuationPlace u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [algebraMapEqOne_4 hu hs.ne, one_mul, one_mul]
  by_cases hValueNonneg_22 : κ = 0
  · subst hValueNonneg_22
    refine ⟨-1, by norm_num, ⟨hMulMembership_6, hSubalgebraBase_2, hValuationPlace_3, fun z d => Or.inl ?_⟩, ⟨hMulMembership_5, hSubalgebraBase, hValuationPlace_2, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have h8Impl : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have hMulNeDivNeZero : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero h8Impl hValueNonneg_22) hπ
  have hcc : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (ι (8 * κ / π))) = logLeNatAbs ((C.S C.root).finsuppStrictBound (ι (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        logLeNatAbs ((C.S y).finsuppStrictBound (ι (8 * κ / π))) = logLeNatAbs ((C.S C.root).finsuppStrictBound (ι (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := logLeNatAbs ((C.S C.root).finsuppStrictBound (ι (8 * κ / π))) with hθ
  have hMulNeValuation : ∀ z, (C.S z).finsuppStrictBound (ι (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hMulNeDivNeZero)
  have valueNeZero_6 : θ < 0 := by
    have logLeMul : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (arithmeticPos_6 _).le hμ 4
      rwa [arithmeticEqPow _ 4 1 (by norm_num), pow_one] at this
    have hMulEqLeTrans : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), hMulEqLeTrans]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have w1Impl := ltIffLtOfLeIffLeLt (hN C.root) lt
    rw [map_one, Valuation.map_one] at w1Impl
    rcases (valueNonpos_10 (hMulNeValuation _) w1Impl.le).lt_or_eq with h | h
    · exact h
    · exact absurd (mvPolynomialEqAeval_8 (hMulNeValuation _) one_ne_zero (by rw [h, valueEqZero_15]) (by rw [(C.S C.root).hPrimrecSuccEqZero, normRightCongrRight])) w1Impl.ne
  have hMapOfNatDistinct : (8 : F) ≠ 0 := by rw [← map_ofNat ι 8]; exact (map_ne_zero _).2 h8Impl
  have hXEqMul : ∀ (z : C.V) (x m : F), x = ι (8 * κ / π) * (m / ι (8 * la)) →
      (C.S z).finsuppStrictBound m ≤ (C.S z).finsuppStrictBound (ι (8 * la)) * max 1 ((C.S z).finsuppStrictBound (a 1)) ^ 3 →
      (C.S z).finsuppStrictBound x = 0 ∨ logLeNatAbs ((C.S z).finsuppStrictBound x) ≤ θ + (3 : ℕ) * max 0 (logLeNatAbs ((C.S z).finsuppStrictBound (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have submoduleInProof_24 : max 1 ((C.S z).finsuppStrictBound (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have addBound_23 : (C.S z).finsuppStrictBound (ι (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero h8Impl hs.ne))
    have b : (C.S z).finsuppStrictBound x ≤ (C.S z).finsuppStrictBound (ι (8 * κ / π)) * max 1 ((C.S z).finsuppStrictBound (a 1)) ^ 3 := by
      rw [hx, (C.S z).finsuppStrictBound.map_mul, map_div₀ (C.S z).finsuppStrictBound]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 addBound_23), mul_comm]; exact hm
    have := AlgEtaleCoordinatesCondition.powLePowLeftSuccLeSuccLe ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (hMulNeValuation z) (pow_ne_zero _ submoduleInProof_24)) b
    rw [mulBoundInProof_5 (hMulNeValuation z) (pow_ne_zero _ submoduleInProof_24), subEqCard_2 submoduleInProof_24, maxIdentity_243 (C.S z) ht0Impl, hcc z] at this
    exact this
  refine ⟨θ, valueNeZero_6, ⟨hMulMembership_6, hSubalgebraBase_2, hValuationPlace_3, fun z d => ?_⟩, ⟨hMulMembership_5, hSubalgebraBase, hValuationPlace_2, fun z d => ?_⟩⟩
  · have ambientImpl_2 := (subLePow_3 (C.S z) hs _ (le_max_left _ _) (boundedDegreePolynomial z) (bp z) d).1
    refine hXEqMul z _ _ ?_ ambientImpl_2
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have ambientImpl_2 := (subLePow_3 (C.S z) hs _ (le_max_left _ _) (boundedDegreePolynomial z) (bp z) d).2
    have e := hXEqMul z (-((fun δ => (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π) ((C.S z).δ d) -
      (fun δ => (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * ι la) - y1Impl) / ι π) (C.S z).δ0)) _ ?_ ambientImpl_2
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end famGt_13

end Arithmetic.TwoAdicEighthPowers.EdgeEdgeTheory
