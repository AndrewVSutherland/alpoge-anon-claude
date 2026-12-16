module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.SizeArithmetic.EraseFinsupp
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open AbcStatement NumberField Module Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Fintype (card)

section Values
variable {K L : Type} [Field K] [Field L] (z : PointImpl K L)

private theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

private theorem algebraMapInProof_2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z (z.A.mul_mem ha hb), pointEq z ha, pointEq z hb, ← map_mul]
  rfl

private theorem addNePadicValRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [pointEq z (z.A.add_mem ha hb), pointEq z ha, pointEq z hb, ← map_add]
  rfl

private theorem algebraMapEqSum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, pointEq z z.A.zero_mem]
    exact map_zero z.φ
  | insert a s ha ih =>
    have hs : ∑ i ∈ s, f i ∈ z.A := z.A.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfaImpl : f a ∈ z.A := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addNePadicValRat z hfaImpl hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem detEqMatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := fun i j => ⟨M i j, h i j⟩
  have hdetImpl : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  have hmem : M.det ∈ z.A := hdetImpl ▸ SetLike.coe_mem _
  rw [pointEq z hmem, show (⟨M.det, hmem⟩ : z.A) = M'.det from Subtype.ext hdetImpl, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, pointEq z (h i j)]

private theorem valuationNeZero {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have h1 := algebraMapInProof_2 z ha hi
  rw [mul_inv_cancel₀ h0, h, zero_mul, pointEq z z.A.one_mem] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

end Values

section PairFilterLogUpdateCommData

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem algOfSizeGtAlgebraMap {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {y : τ → A} {x : A}
    (h : AlgOfSize e y x) : AlgOfSize e (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have hfunImpl : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [hfunImpl, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem algOfSize_25 {τ K : Type} [Field K] (y : τ → K) {a : K} (ha : a = 0 ∨ a = 1) :
    AlgOfSize 1 y a := by
  rcases ha with rfl | rfl
  · simpa using (SizeCalculus.hnoneInProof y 0 0).2.2 0 (by simp)
  · simpa using (SizeCalculus.hnoneInProof y 0 0).2.2 1 (by simp)

private theorem famGt_7 (E : FieldCharZeroCharZeroQuotData) (D : Derivation ℚ E.K E.K) {e : ℕ} (he : 1 ≤ e) (hc : card E.τ ≤ e)
    (hD : ∀ i, D (E.y i) = 0 ∨ D (E.y i) = 1) : E.FamImpl e fun i => D (E.y i) :=
  ⟨hc, hc, fun i => algOfSize he (algOfSize_25 E.y (hD i))⟩

end PairFilterLogUpdateCommData

section Linear

private theorem mulSumSumComm_2 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : ArithmeticCondition_111 ℓ m Q) (E : τ → σ → F) {hMap_8 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, hMap_8 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : ArithmeticCondition_111 hMap_8 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem arithmeticInProof_144 {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : InfinitePlaceFinitePlaceCondition N x ℓ f m) (E : τ → σ → F) {hMap_8 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, hMap_8 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    InfinitePlaceFinitePlaceCondition N x hMap_8 f m' :=
  ⟨fun v => mulSumSumComm_2 (h.1 v) E hℓ hm, fun w => mulSumSumComm_2 (h.2 w) E hℓ hm⟩

private theorem finSumFinEquivGt {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : ExpPrimesCondition E Λ f m) (I : τ → σ) : ExpPrimesCondition E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, hBoundedDegreeIdentity_4, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => hBoundedDegreeIdentity_4 (I a), fun φ a => hm φ (I a)⟩

private theorem submatrixNeZero {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hzeroImpl : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g hzeroImpl)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, hspanImpl, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, hspanImpl, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

private theorem gEqZero_4 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

private theorem gEqZero_6 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Linear

section NumberFieldLogHeightCondition

private theorem numBoundInProof_2 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) ≤ 2 * ht q := by
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [Int.cast_natCast, ← div_eq_mul_inv, Rat.cast_def]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h1 : ht (q : F) ≤ ht (q.num : F) + ht ((q.den : ℤ) : F) := by
    simp only [ht]
    rw [hq, ← add_div]
    refine div_le_div_of_nonneg_right ((Height.logHeight₁_mul_le _ _).trans ?_) hd.le
    rw [Height.logHeight₁_inv]
  rw [Corollaries.natAbsBound, Corollaries.natAbsBound] at h1
  have hq' : ht q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
    exact Rat.logHeight₁_eq_log_max q
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max q.num.natAbs q.den : ℕ) : ℝ) = max (q.num.natAbs : ℝ) (q.den : ℝ) := Nat.cast_max _ _
  have hA : Real.log (max |(q.num : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, habs]
    exact Real.log_le_log (lt_max_of_lt_right one_pos) (max_le_max le_rfl hden)
  have hB : Real.log (max |((q.den : ℤ) : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_left hden]
    exact Real.log_le_log (by linarith) (le_max_right _ _)
  linarith

private def primesInProof_6 (N : ℕ) : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime

private theorem qMemPrimes {N : ℕ} (hN : 0 < N) (q : Nat.Primes) (hq : (q : ℕ) ∣ N) : q ∈ primesInProof_6 N :=
  Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN hq)))

private theorem primesLeAdd_2 (N : ℕ) : eNNRealLeMetric (primesInProof_6 N) ≤ ((N + 1) * N : ℕ) := by
  unfold eNNRealLeMetric
  have hq : ∀ q ∈ primesInProof_6 N, Real.log (q : ℕ) ≤ N := fun q hq => by
    have h1 : (q : ℕ) ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_subtype.1 hq))
    have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h3 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    linarith [Real.log_le_sub_one_of_pos h2]
  have hc : (primesInProof_6 N).card ≤ N + 1 := by
    exact (Finset.card_subtype Nat.Prime (Finset.range (N + 1))).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  calc ∑ q ∈ primesInProof_6 N, Real.log (q : ℕ) ≤ ∑ _q ∈ primesInProof_6 N, (N : ℝ) := Finset.sum_le_sum hq
    _ = (primesInProof_6 N).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1) * N : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end NumberFieldLogHeightCondition

section MatrixLinearIndependentCondition

private def blockSizeAddLeAdd (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) : FieldCharZeroCharZeroQuotData :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := Field.SizedImpl.indep hX }

private def algebraMapIndep (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁] :
    FieldCharZeroCharZeroQuotData :=
  { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K K₁ ∘ X.y,
    indep := (Field.SizedImpl.indep hX).map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective }

private theorem supportedMembership (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) (k : X.γ) : X.c k ∈ X.κ := by
  rw [Field.SizedImpl.base hX]
  exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩

private theorem inlVerticalEq (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    X.D a (X.y i) = 0 ∨ X.D a (X.y i) = 1 := by
  rcases i with i | i
  · exact Or.inl (X.vertical a _ (supportedMembership X hX (X.j i)))
  · change X.D a (X.T i) = 0 ∨ X.D a (X.T i) = 1
    rw [X.dual]
    split_ifs <;> simp

private theorem algebraMapIdentity_279 (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) {K₁ : Type} [Field K₁] [CharZero K₁]
    [Algebra X.K K₁] (𝒯 : TowerConstantsImpl X.K K₁ X.s) (hO : ArithmeticHeightTransferCondition X 𝒯) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    𝒯.D a (algebraMap X.K K₁ (X.y i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.y i)) = 1 := by
  rcases i with i | i
  · exact Or.inl (𝒯.vertical a _ (hO.1 ▸ supportedMembership X hX (X.j i)))
  · change 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 1
    rw [← hO.2, 𝒯.dual]
    split_ifs <;> simp

end MatrixLinearIndependentCondition

section Bounds

private theorem subgroupIffMatrix {G : ℕ → ℕ} (hG : ValuationCondition G) {g n N c γ : ℕ} (hn : n ≤ g) (hN : N ≤ G g) (hc : c ≤ G g)
    (hγ : γ ≤ g) : 4 * n * (g + 1) ≤ G^[4] g ∧
      4 * (g + 1) * (n * ((N + 1) * N) + G (n + N + c) + G g) ≤ G^[99] g ∧ 8 * (g + 1) * (G g * γ) ≤ G^[99] g := by
  have analyticAtInProof : n ≤ G^[0] g := hn
  have g1 : g + 1 ≤ G^[1] g := hG.valuationStrictBound_2 g
  have mulEqInr : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have hN1 : N ≤ G^[1] g := hN
  have hc1 : c ≤ G^[1] g := hc
  have hG1Impl : G g ≤ G^[1] g := le_rfl
  have wittVector_7 : 1 ≤ G^[1] g := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * n ≤ G^[3] g := hG.mulLeMax (by omega : 4 ≤ G^[2] g) (hG.up analyticAtInProof (by norm_num))
    exact hG.mulLeMax h1 (hG.up g1 (by norm_num))
  · have a1 : N + 1 ≤ G^[2] g := hG.add_memInProof hN1 wittVector_7
    have a2 : (N + 1) * N ≤ G^[3] g := hG.mulLeMax a1 (hG.up hN1 (by norm_num))
    have a3 : n * ((N + 1) * N) ≤ G^[4] g := hG.mulLeMax (hG.up analyticAtInProof (by norm_num)) a2
    have b1Impl : n + N ≤ G^[2] g := hG.add_memInProof (hG.up analyticAtInProof (by norm_num)) hN1
    have b2Impl : n + N + c ≤ G^[3] g := hG.add_memInProof b1Impl (hG.up hc1 (by norm_num))
    have s1 : n * ((N + 1) * N) + G (n + N + c) ≤ G^[5] g := hG.add_memInProof a3 (hG.powBoundInProof_4 b2Impl)
    have s2 : n * ((N + 1) * N) + G (n + N + c) + G g ≤ G^[6] g := hG.add_memInProof s1 (hG.up hG1Impl (by norm_num))
    have f1 : 4 * (g + 1) ≤ G^[3] g := hG.mulLeMax (by omega) (hG.up g1 (by norm_num))
    exact hG.up (hG.mulLeMax (hG.up f1 (by norm_num)) s2) (by norm_num)
  · have e1 : 8 * (g + 1) ≤ G^[3] g := hG.mulLeMax mulEqInr (hG.up g1 (by norm_num))
    have e2 : G g * γ ≤ G^[2] g := hG.mulLeMax hG1Impl (hG.up (hγ.trans (le_refl (G^[0] g))) (by norm_num))
    exact hG.up (hG.mulLeMax e1 (hG.up e2 (by norm_num))) (by norm_num)

private theorem logBound_15 {g n N γ L Gg ExpLieCondition W : ℕ} {J m S : ℝ} (hn : 4 * n * (g + 1) ≤ L)
    (hc : 4 * (g + 1) * (n * ((N + 1) * N) + ExpLieCondition + Gg) ≤ W) (hγ : 8 * (g + 1) * (Gg * γ) ≤ W) (realInProof_94 : (W : ℝ) ≤ J)
    (hW : 0 < W) (hm : m ≤ ((N + 1) * N : ℕ)) (hS : W * S ≤ γ * (2 * J)) :
    n * (m + J / (L + 1)) + ExpLieCondition + Gg * (1 + S) ≤ J / (g + 1) := by
  have hJImpl : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) realInProof_94
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [le_div_iff₀ hg]
  have hn' : (4 * n * (g + 1) : ℝ) ≤ L + 1 := by
    have : ((4 * n * (g + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast hn
    push_cast at this
    linarith
  have k1Impl : n * (J / (L + 1)) * (g + 1) ≤ J / 4 := by
    have hx : 0 ≤ J / (L + 1) := div_nonneg hJImpl hL.le
    have hxL : J / (L + 1) * (L + 1) = J := div_mul_cancel₀ J hL.ne'
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have hc' : (4 * (g + 1) * (n * ((N + 1) * N) + ExpLieCondition + Gg) : ℝ) ≤ W := by exact_mod_cast hc
  have hm' : n * m ≤ n * ((N + 1) * N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
    push_cast at this
    exact this
  have k2Impl : (n * m + ExpLieCondition + Gg) * (g + 1) ≤ J / 4 := by nlinarith
  have hγ' : (8 * (g + 1) * (Gg * γ) : ℝ) ≤ W := by exact_mod_cast hγ
  have k3 : Gg * S * (g + 1) ≤ J / 4 := by
    have h1 : W * (Gg * S * (g + 1)) ≤ W * (J / 4) := by
      have h2 : W * (Gg * S * (g + 1)) ≤ (Gg : ℝ) * (g + 1) * (γ * (2 * J)) := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ Gg * (g + 1))
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hγ' hJImpl]
    exact le_of_mul_le_mul_left h1 hW'
  nlinarith

end Bounds

theorem sizeHeight : AbcStatementTowerCondition := by
  classical
  intro hclosedInProof_2 G G' hL hS hV hC hE hF hSB X g J K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n aevalEqPolynomial B _ u hTypeInProof_9 hO hD hgen hcard hx hu hlj
    F _ _ z hz maxNonnegative_9 a b
  have hG : ValuationCondition G := hL.1
  obtain ⟨hX, -, g', hg', toNatInProof_17, -⟩ := id hTypeInProof_9
  have hcXImpl := Field.SizedImpl.card_le hX
  have deep : ∀ k ≤ 96, X.DisjointSubgroupEquivCondition G (G^[k] g) J := fun k hk =>
    hclosedInProof_2 G G' X g _ k J hG (hG.bLePow k g) le_rfl (fun b _ => hL.le le_rfl (by omega)) hTypeInProof_9
  have hDerivativeIdentity_2 : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have liftInProof_38 : ∀ {k : ℕ}, 1 ≤ k → G g ≤ G^[k] g := fun hk => hG.powLeSize (i := 1) hk le_rfl
  set Y := algebraMap X.K K₁ ∘ X.y with hY
  let E₁ := algebraMapIndep X hX K₁
  obtain ⟨phiInProof_4, toSInProof, -, -, -, -, -, ofSymmApply, -⟩ := hS
  have hAlgOfSize_2 : ∀ {k : ℕ} (y : K₁), k ≤ 4 → AlgOfSize (G^[k] g) Y y → y ∈ z.A := fun y hk hy =>
    hz y (algOfSize (hL.le le_rfl (by omega)) hy)
  have hLeRflIdentity_17 : AlgOfSizeCondition (G g) Y z := fun y hy => hz y (algOfSize (hL.le (i := 1) le_rfl (by norm_num)) hy)
  have hFamIdentity_4 : ∀ c, E₁.FamImpl (G g) fun i => 𝒯.D c (E₁.y i) := fun c =>
    famGt_7 E₁ (𝒯.D c) (by have := hG.valuationStrictBound_2 g; omega) (by simp only [E₁, algebraMapIndep]; omega) (algebraMapIdentity_279 X hX 𝒯 hO c)
  have hAlgOfSizeIdentity_12 : ∀ c y, AlgOfSize (G g) Y y → AlgOfSize (G^[2] g) Y (𝒯.D c y) := fun c y hy =>
    ofSymmApply E₁ (G g) (𝒯.D c) y (hFamIdentity_4 c) hy
  obtain ⟨n', B', _, t, u', A, hn', hli, hA, hfr⟩ := hC X g K₁ 𝒯 K₀ μ ι x n aevalEqPolynomial B u hX hO hgen hcard hx hu hlj
  have hDeep : n' ≤ g := by omega
  obtain ⟨Φ, N, inlInr, hMulBound_25, naturalInProof_44, mvPowerSeriesConstantCoeff_4, hexpImpl⟩ := hE X g K₁ 𝒯 hX hO
  obtain ⟨e, he, valuationWithZero_4⟩ := hF X (primesInProof_6 N) Φ (G^[4] g) J (deep 4 (by norm_num))
    ⟨naturalInProof_44.1.trans (liftInProof_38 (by norm_num)), fun f hf => algOfSize (liftInProof_38 (by norm_num)) (naturalInProof_44.2 f hf)⟩ mvPowerSeriesConstantCoeff_4
  let E₀ := blockSizeAddLeAdd X hX
  have zMod_4 : X.IntermediateFieldValMaskMaskData (G^[4] g) (G^[4] g) J := (hV X _ J).1 (deep 4 (by norm_num))
  have addBound : X.IntermediateFieldValMaskMaskData (G^[3] g) (G (G^[3] g)) J :=
    ⟨(deep 3 (by norm_num)).1, (deep 3 (by norm_num)).2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact zMod_4.2.2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact zMod_4.2.2.2⟩
  have hFamIdentity_5 : ∀ c, E₀.FamImpl (G g) fun i => X.D c (E₀.y i) := fun c =>
    famGt_7 E₀ (X.D c) (by have := hG.valuationStrictBound_2 g; omega) (by simp only [E₀, blockSizeAddLeAdd]; omega) (inlVerticalEq X hX c)
  have hAlgOfSizeIdentity_14 : ∀ f ∈ Φ, ∀ c, AlgOfSize (G^[3] g) X.y (X.D c f / f) := fun f hf c => by
    have h1 : AlgOfSize (G g) E₀.y f := naturalInProof_44.2 f hf
    have h2 := ofSymmApply E₀ (G g) (X.D c) f (hFamIdentity_5 c) h1
    have h3 := (phiInProof_4 E₀ (G g) f f h1 h1).2.2.2.1
    rw [div_eq_mul_inv]
    exact (phiInProof_4 E₀ (G (G g)) _ _ h2 h3).2.1
  have castInProof_13 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf =>
    zMod_4.2.2.2 f (algOfSize (liftInProof_38 (by norm_num)) (naturalInProof_44.2 f hf))
  have hDeep_2 : ∀ f ∈ Φ, ∀ c, X.D c f / f ∈ X.z.A := fun f hf c =>
    zMod_4.2.2.2 _ (algOfSize (hG.powLeSize (by norm_num) le_rfl) (hAlgOfSizeIdentity_14 f hf c))
  have rEqZero : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ =>
    ((hV X _ J).2 addBound φ (algOfSize (liftInProof_38 (by norm_num)) (naturalInProof_44.2 φ φ.2))).1 (mvPowerSeriesConstantCoeff_4 φ φ.2)
  have hzf : ∀ f ∈ Φ, z.val (algebraMap X.K K₁ f) = (X.z.val f : F) := fun f hf => maxNonnegative_9 f (castInProof_13 f hf)
  have hzmImpl : ∀ f ∈ Φ, ∀ c, z.val (𝒯.D c (algebraMap X.K K₁ f) / algebraMap X.K K₁ f) =
      (X.z.val (X.D c f / f) : F) := fun f hf c => by
    rw [hD, ← map_div₀]
    exact maxNonnegative_9 _ (hDeep_2 f hf c)
  have hAlgOfSizeIdentity_2 : ∀ β k, AlgOfSize (G g) Y (u' β k) := fun β k => algOfSize hDerivativeIdentity_2 ((hA β).2 k).2.1
  have hAlgebraicIndependentIdentity_7 : ∀ β k, AlgOfSize (G g) Y (u' β k)⁻¹ := fun β k =>
    (phiInProof_4 E₁ g _ _ ((hA β).2 k).2.1 ((hA β).2 k).2.1).2.2.2.1
  have hMatrixNonneg : ∀ β l k, AlgOfSize (G g) Y (A β l k) := fun β l k => ((hA β).2 k).2.2.1 l
  have hdA : ∀ β, AlgOfSize (G^[2] g) Y (A β).det := fun β =>
    (toSInProof E₁ (G g) (Fin n')).2 (A β) (by rw [Fintype.card_fin]; omega) fun l k => hMatrixNonneg β l k
  have hAlgOfSizeIdentity_13 : ∀ β, AlgOfSize (G^[3] g) Y (A β).det⁻¹ := fun β => (phiInProof_4 E₁ _ _ _ (hdA β) (hdA β)).2.2.2.1
  let Dt : Matrix (Fin X.s) (Fin n') K₁ := fun c l => 𝒯.D c (ι (x (t l)))
  have hDt : ∀ c l, AlgOfSize (G^[2] g) Y (Dt c l) := fun c l => hAlgOfSizeIdentity_12 c _ (algOfSize hDerivativeIdentity_2 (hx (t l)))
  obtain ⟨I₀, hI₀⟩ := submatrixNeZero Dt (gEqZero_6 hli)
  have hδ : AlgOfSize (G^[3] g) Y (Dt.submatrix I₀ id).det :=
    (toSInProof E₁ (G^[2] g) (Fin n')).2 _ (by rw [Fintype.card_fin]; have := hG.bLePow 2 g; omega)
      fun i j => hDt _ _
  have hAlgOfSizeIdentity_3 : AlgOfSize (G^[4] g) Y (Dt.submatrix I₀ id).det⁻¹ := (phiInProof_4 E₁ _ _ _ hδ hδ).2.2.2.1
  have hAevalEqBy : ∀ β l k, A β l k ∈ z.A := fun β l k => hAlgOfSize_2 (k := 1) _ (by norm_num) (hMatrixNonneg β l k)
  have hDeep_3 : ∀ c l, Dt c l ∈ z.A := fun c l => hAlgOfSize_2 _ (by norm_num) (hDt c l)
  let SizedSubringUnivDescPochhammerClass : Matrix (Fin X.s) (Fin n') F := Dt.map z.val
  have hDz : (SizedSubringUnivDescPochhammerClass.submatrix I₀ id).det ≠ 0 := by
    have h := detEqMatrix z (Dt.submatrix I₀ id) fun i j => hDeep_3 _ _
    rw [show SizedSubringUnivDescPochhammerClass.submatrix I₀ id = (Dt.submatrix I₀ id).map z.val from rfl, ← h]
    exact valuationNeZero z hI₀ (hAlgOfSize_2 _ (by norm_num) hδ) (hAlgOfSize_2 _ le_rfl hAlgOfSizeIdentity_3)
  let iooCarrier : Matrix (Fin X.s) (Fin X.s) F := (Rat.castHom F).mapMatrix e
  have heF : iooCarrier.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).2 he
  let M := iooCarrier * SizedSubringUnivDescPochhammerClass
  have hM : ∀ v, M *ᵥ v = 0 → v = 0 := fun v hvImpl =>
    gEqZero_4 hDz v
      (Matrix.eq_zero_of_mulVec_eq_zero heF (by rw [Matrix.mulVec_mulVec]; exact hvImpl))
  obtain ⟨I, hI⟩ := submatrixNeZero M hM
  let ℓ : B' → Matrix (Fin n') (Fin n') F := fun β i k => ∑ c, iooCarrier (I i) c * z.val (𝒯.D c (u' β k) / u' β k)
  have hℓ : ∀ β, ℓ β = M.submatrix I id * (A β).map z.val := by
    intro β
    ext i k
    have hvImpl : ∀ c, z.val (𝒯.D c (u' β k) / u' β k) = ∑ l, SizedSubringUnivDescPochhammerClass c l * z.val (A β l k) := by
      intro c
      rw [((hA β).2 k).2.2.2 c, algebraMapEqSum z _ _ fun l _ => z.A.mul_mem (hDeep_3 c l) (hAevalEqBy β l k)]
      exact Finset.sum_congr rfl fun l _ => algebraMapInProof_2 z (hDeep_3 c l) (hAevalEqBy β l k)
    simp only [ℓ, M, hvImpl, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  have hDetEqSubmatrix : ∀ β, (ℓ β).det = (M.submatrix I id).det * z.val (A β).det := fun β => by
    rw [hℓ, Matrix.det_mul, detEqMatrix z (A β) (hAevalEqBy β)]
  have hRingOfIntegersIdentity : ∀ β k, InfinitePlaceFinitePlaceCondition N (z.val (u' β k)) (fun i => ℓ β i k) (fun φ : Φ => ((X.z.val φ : ℚ) : F))
      fun (φ : Φ) i => (((e *ᵥ X.row X.D φ) (I i) : ℚ) : F) := by
    intro β k
    have hx' := hexpImpl F z hLeRflIdentity_17 (u' β k) ((hA β).2 k).2.1
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((X.z.val φ : ℚ) : F) :=
      funext fun φ => hzf φ φ.2
    have hm : (fun (φ : Φ) c => z.val (𝒯.D c (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) =
        fun (φ : Φ) c => ((X.z.val (X.D c φ / φ) : ℚ) : F) := funext fun φ => funext fun c => hzmImpl φ φ.2 c
    rw [hf, hm] at hx'
    refine arithmeticInProof_144 hx' (fun i c => iooCarrier (I i) c) (fun i => rfl) fun φ i => ?_
    simp only [Matrix.mulVec, dotProduct, EtaleCoordinates.row, iooCarrier, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.coe_castHom]
  obtain ⟨a', b', h1⟩ := hfr F z hLeRflIdentity_17 a b
  have hsum := hSB n' N F B' Φ (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) ℓ (M.submatrix I id).det
    (fun φ => X.z.val φ) (fun φ i => (e *ᵥ X.row X.D φ) (I i)) (primesInProof_6 N)
    (eNNRealLeMetric (primesInProof_6 N) + J / ((G^[4] g : ℕ) + 1)) inlInr hI
    (fun β => ⟨valuationNeZero z (hA β).1 (hAlgOfSize_2 _ (by norm_num) (hdA β)) (hAlgOfSize_2 _ (by norm_num) (hAlgOfSizeIdentity_13 β)),
      fun k => valuationNeZero z ((hA β).2 k).1 (hAlgOfSize_2 (k := 1) _ (by norm_num) (hAlgOfSizeIdentity_2 β k))
        (hAlgOfSize_2 (k := 1) _ (by norm_num) (hAlgebraicIndependentIdentity_7 β k)), (hDetEqSubmatrix β).symm⟩)
    rEqZero (qMemPrimes inlInr) (finSumFinEquivGt valuationWithZero_4 I) hRingOfIntegersIdentity a' b'
  rw [Fintype.card_coe] at hsum
  have hS' : (G' g' : ℝ) * ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ card X.γ * (2 * J) := by
    rw [Finset.mul_sum]
    calc ∑ k, (G' g' : ℝ) * ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ ∑ _k : X.γ, 2 * J :=
          Finset.sum_le_sum fun k _ => by
            rw [maxNonnegative_9 _ (X.mem.1 k)]
            have := toNatInProof_17.2 k
            nlinarith [numBoundInProof_2 (F := F) (X.z.val (X.c k)), (Nat.cast_nonneg (α := ℝ) (G' g'))]
      _ = card X.γ * (2 * J) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨iffSubringSubMembership, hSubringEqPowPos, subringInProof_30⟩ := subgroupIffMatrix hG hDeep hMulBound_25 naturalInProof_44.1 (show card X.γ ≤ g by omega)
  have hW : G^[99] g ≤ G' g' := (hG.powLeSize le_rfl hg').trans (hL.2 g')
  have hWpos : 0 < G' g' := by have := hG.addLeMax 99 g; omega
  have key := logBound_15 iffSubringSubMembership (hSubringEqPowPos.trans hW) (subringInProof_30.trans hW) toNatInProof_17.1 hWpos (primesLeAdd_2 N) hS'
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have k1Impl := mul_le_mul_of_nonneg_left key hd
  have k2Impl : (finrank ℚ F : ℝ) * (n' * (eNNRealLeMetric (primesInProof_6 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card)) +
      finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) =
      finrank ℚ F * (n' * (eNNRealLeMetric (primesInProof_6 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card) +
        G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) := by ring
  linarith

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
