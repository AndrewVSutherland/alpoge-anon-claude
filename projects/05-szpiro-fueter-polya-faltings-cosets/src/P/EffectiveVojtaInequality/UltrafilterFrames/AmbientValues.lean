module
public import P.EffectiveVojtaInequality.UltrafilterFrames.TowerConstants
public import P.EffectiveHeightBounds.WittVectorHeights.ToAlgebra

@[expose] public section

noncomputable section

namespace Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.ArithmeticCondition_551
open NumberField Module AbcStatement Filter Matrix Height

theorem numBoundInProof_3 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) = ht q := by
  have periodPair : (fun k => algebraMap ℚ F (![q, 1] k)) = ![(q : F), 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (q : F) = mulHeight₁ q ^ finrank ℚ F := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← periodPair, Arithmetic.Roth.Subspace.heightIdentity]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  simp only [ht, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, finrank_self, Nat.cast_one, div_one]
  field_simp

theorem mulSumSumComm_2 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : ArithmeticCondition_111 ℓ m Q) (E : τ → σ → F) {hMap_8 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, hMap_8 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : ArithmeticCondition_111 hMap_8 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem arithmeticInProof_144 {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : InfinitePlaceFinitePlaceCondition N x ℓ f m) (E : τ → σ → F) {hMap_8 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, hMap_8 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    InfinitePlaceFinitePlaceCondition N x hMap_8 f m' :=
  ⟨fun v => mulSumSumComm_2 (h.1 v) E hℓ hm, fun w => mulSumSumComm_2 (h.2 w) E hℓ hm⟩

theorem finSumFinEquivGt {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : ExpPrimesCondition E Λ f m) (I : τ → σ) : ExpPrimesCondition E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, hBoundedDegreeIdentity_4, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => hBoundedDegreeIdentity_4 (I a), fun φ a => hm φ (I a)⟩

theorem submatrixNeZero {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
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

theorem gEqZero_4 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

theorem gEqZero_6 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem sumIdentity_651 (values : ContinuousDifferentiableAtCondition.DerivationValuationCondition) {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (𝔸 : UltrafilterNumberFieldFieldCharData U J F) {σ : Type} [Fintype σ] (x y : σ → 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i (∑ b, x b * y b) = ∑ b, 𝔸.val i (x b) * 𝔸.val i (y b) := by
  have hs := ((values U J F 𝔸).2.2.2.2.2.1 σ Finset.univ fun b => x b * y b)
  have hm : ∀ᶠ i in U, ∀ b, 𝔸.val i (x b * y b) = 𝔸.val i (x b) * 𝔸.val i (y b) :=
    eventually_all.2 fun b => 𝔸.val_mul (x b) (y b)
  filter_upwards [hs, hm] with i hi hmi
  rw [hi.1]
  exact Finset.sum_congr rfl fun b _ => hmi b

end Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.ArithmeticCondition_551

namespace Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
open NumberField Module AbcStatement Filter Matrix ArithmeticCondition_551

set_option maxHeartbeats 1000000 in
theorem ambientValues : ArithmeticCondition_551 := by
  classical
  intro ambientImpl values points isAlgebraicAdjoin towerImpl expansionInProof_2 expansion free sum P 𝒰 d ε hε
  refine ⟨fun V => ?_⟩
  obtain ⟨rationalInProof_8⟩ := ambientImpl V.U V.J (fun _ => ℚ) V.tendsto
  let 𝒮 : UltrafilterTendstoTendstoCharZero := ⟨V.U, V.J, V.tendsto, rationalInProof_8, fun _ => ∅, 0, by simp⟩
  obtain ⟨j, hj, halg⟩ := isAlgebraicAdjoin V.U V.J V.F d rationalInProof_8 V.𝔸 V.tendsto V.degree
  have hfg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact P.hIntermediateFieldEqTop⟩
  obtain ⟨X, K₁, _, _, _, 𝒯, ι₀, ι₁, hκ, hι, hj₁, hD⟩ := towerImpl 𝒮 V.𝔸.L j P.K V.ι hfg halg
  obtain ⟨n, B, _, t, u, A, S, G₁, N₁, hli, hA, hS, hbound⟩ := expansionInProof_2 P 𝒰 X.K K₁ X.s 𝒯 ι₀
  obtain ⟨Φ, G₂, N₂, hN₂, hΦ, hexpImpl⟩ :=
    expansion X.K K₁ X.s 𝒯 (Finset.univ.image fun p : B × Fin n => u p.1 p.2)
  obtain ⟨C, hC⟩ := sum n N₂ Φ.card hN₂
  set η : ℝ := ε / (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) with habInProof
  have hη : 0 < η := by positivity
  have hAlgebraMapEqMapPow_2 : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) = ε := by rw [habInProof]; field_simp
  set ε' : ℝ := ε / (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) with cardInProof_158
  have hε' : 0 < ε' := by positivity
  have hCardEqFieldSimp : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) = ε := by rw [cardInProof_158]; field_simp
  set M₀ : ℝ := 2 * ((d : ℝ) * |C| + d * N₁) / ε + 1 with valuesInProof_9
  have hValues_5 : 0 ≤ M₀ := by positivity
  let E : Finset Nat.Primes := N₂.primeFactors.subtype Nat.Prime
  have hE : ∀ q : Nat.Primes, (q : ℕ) ∣ N₂ → q ∈ E := fun q hq =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨q.2, hq, hN₂.ne'⟩)
  have hENNRealGt : ∀ᶠ i in 𝒮.U, ∑ q ∈ E, Real.log (q : ℕ) ≤ η * 𝒮.J i := by
    show ∀ᶠ i in (V.U : Filter ℕ), ∑ q ∈ E, Real.log (q : ℕ) ≤ η * V.J i
    filter_upwards [V.tendsto.eventually_ge_atTop ((∑ q ∈ E, Real.log (q : ℕ)) / η)] with i hi
    rw [div_le_iff₀ hη] at hi
    linarith
  obtain ⟨e, he, valuationWithZero_4⟩ := free 𝒮 X Φ (fun _ => E) η hΦ hη hENNRealGt
  let matrixInProof_979 : Matrix (Fin X.s) (Fin n) K₁ := fun b l => 𝒯.D b (t l)
  obtain ⟨I₀, hI₀⟩ := submatrixNeZero matrixInProof_979 (gEqZero_6 hli)
  let M : Matrix (Fin X.s) (Fin n) V.𝔸.L := e.map j * matrixInProof_979.map ι₁
  have hM : ∀ g, M *ᵥ g = 0 → g = 0 := by
    intro g hg
    have heImpl : (e.map j).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero j).2 he
    have h1 : matrixInProof_979.map ι₁ *ᵥ g = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero heImpl (by rw [Matrix.mulVec_mulVec]; exact hg)
    refine gEqZero_4 (I := I₀) ?_ g h1
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι₁).2 hI₀
  obtain ⟨I, hI⟩ := submatrixNeZero M hM
  set c : V.𝔸.L := (M.submatrix I id).det with submoduleInProof_696
  let matrixSubmatrix_4 : B → Matrix (Fin n) (Fin n) V.𝔸.L := fun β => M.submatrix I id * (A β).map ι₁
  have hLe_97 : ∀ β a k, matrixSubmatrix_4 β a k = ∑ b, j (e (I a) b) * ι₁ (𝒯.D b (u β k) / u β k) := by
    intro β a k
    simp only [matrixSubmatrix_4, M, matrixInProof_979, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, ((hA β).2 k).2,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hdetImpl : ∀ β, (matrixSubmatrix_4 β).det = c * ι₁ (A β).det := fun β => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact Matrix.det_mul _ _
  have hAlgebraMapIdentity_210 : ∀ y : X.K, j (X.ι y) = ι₁ (algebraMap X.K K₁ y) := fun y => (RingHom.congr_fun hj₁ y).symm
  have hLogLeL : ∀ (φ : X.K) (b' : Fin X.s), j ((e *ᵥ X.coeffIdentity_2 X.D φ) b') =
      ∑ b, j (e b' b) * ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ) := by
    intro φ b'
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, FieldCharZeroCharZeroData.coeffIdentity_2, hAlgebraMapIdentity_210, map_div₀, hD]
  let univImage_41 : Finset K₁ := G₁ ∪ G₂ ∪ (Finset.univ.image fun β => ι₀ (P.matrixDet (𝒰.u β))) ∪
    (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∪ (Finset.univ.image fun β => (A β).det) ∪
    (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∪
    (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∪
    (Φ.image (algebraMap X.K K₁)) ∪
    (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∪
    S.image (algebraMap X.K K₁)
  have hinImpl : ∀ g, (g ∈ G₁ ∨ g ∈ G₂ ∨ g ∈ (Finset.univ.image fun β => ι₀ (P.matrixDet (𝒰.u β))) ∨
      g ∈ (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∨
      g ∈ (Finset.univ.image fun β => (A β).det) ∨ g ∈ (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∨
      g ∈ (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∨
      g ∈ (Φ.image (algebraMap X.K K₁)) ∨
      g ∈ (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∨
      g ∈ S.image (algebraMap X.K K₁)) → g ∈ univImage_41 := by
    intro g hg
    simp only [univImage_41, Finset.mem_union, or_assoc]
    exact hg
  have polynomialMvPolynomial_3 := values V.U V.J V.F V.𝔸
  have hValuesIdentity := values V.U V.J (fun _ => ℚ) rationalInProof_8
  have e0 := points V.U V.J V.F V.𝔸 K₁ ι₁ univImage_41
  have e2 : ∀ᶠ i in V.U, V.𝔸.val i c ≠ 0 := polynomialMvPolynomial_3.2.2.2.1 c hI
  have e3Impl : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (ι₁ (A β).det) ≠ 0 ∧ ∀ k, V.𝔸.val i (ι₁ (u β k)) ≠ 0 :=
    eventually_all.2 fun β => (polynomialMvPolynomial_3.2.2.2.1 _ ((map_ne_zero ι₁).2 (hA β).1)).and
      (eventually_all.2 fun k => polynomialMvPolynomial_3.2.2.2.1 _ ((map_ne_zero ι₁).2 ((hA β).2 k).1))
  have e4 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (matrixSubmatrix_4 β).det = ((matrixSubmatrix_4 β).map (V.𝔸.val i)).det ∧
      V.𝔸.val i (c * ι₁ (A β).det) = V.𝔸.val i c * V.𝔸.val i (ι₁ (A β).det) :=
    eventually_all.2 fun β => (polynomialMvPolynomial_3.2.2.2.2.2.2.2 (Fin n) (matrixSubmatrix_4 β)).and (V.𝔸.val_mul _ _)
  have e5 : ∀ᶠ i in V.U, ∀ φ : Φ, rationalInProof_8.val i (X.ι φ) ≠ 0 ∧
      ((rationalInProof_8.val i (X.ι φ) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => (hValuesIdentity.2.2.2.1 _ ((map_ne_zero X.ι).2 (hΦ φ φ.2))).and
      ((hj (X.ι φ)).mono fun i hi => by rw [← hi, hAlgebraMapIdentity_210])
  have e7Impl : ∀ᶠ i in V.U, ∀ β a k, V.𝔸.val i (matrixSubmatrix_4 β a k) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) * V.𝔸.val i (ι₁ (𝒯.D b (u β k) / u β k)) :=
    eventually_all.2 fun β => eventually_all.2 fun a => eventually_all.2 fun k => by
      rw [hLe_97]
      exact sumIdentity_651 values V.𝔸 (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (u β k) / u β k)
  have e8 : ∀ᶠ i in V.U, ∀ (φ : Φ) a, ((rationalInProof_8.val i ((e *ᵥ X.coeffIdentity_2 X.D (φ : X.K)) (I a)) : ℚ) : V.F i) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) *
        V.𝔸.val i (ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => eventually_all.2 fun a => by
      filter_upwards [hj ((e *ᵥ X.coeffIdentity_2 X.D (φ : X.K)) (I a)), sumIdentity_651 values V.𝔸
        (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)] with i h1 h2
      rw [← h1, hLogLeL, h2]
  have intermediateFieldIndepConditionMap : ∀ᶠ i in V.U, ∀ c ∈ S, ht (rationalInProof_8.val i (X.ι c)) ≤ ε' * V.J i ∧
      ((rationalInProof_8.val i (X.ι c) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ c)) :=
    (eventually_all_finset S).2 fun c hc =>
      (((X.mem_iff c).1 (by rw [← hκ]; exact hS c hc)) ε' hε').and
        ((hj (X.ι c)).mono fun i hi => by rw [← hi, hAlgebraMapIdentity_210])
  have subNeZero : ∀ᶠ i in V.U, M₀ ≤ V.J i := V.tendsto.eventually_ge_atTop M₀
  obtain ⟨i, ⟨z, hz⟩, ⟨a, b, expInProof_151⟩, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl⟩ :=
    (e0.and (V.largeImpl.and (e2.and (e3Impl.and (e4.and (e5.and (valuationWithZero_4.and (e7Impl.and (e8.and (intermediateFieldIndepConditionMap.and subNeZero)))))))))).exists
  have hG : ∀ g ∈ univImage_41, z.val g = V.𝔸.val i (ι₁ g) := fun g hg => (hz g hg).2
  have hfVImpl : infinitePlaceMult (fun β => V.𝔸.val i (V.ι (P.matrixDet (𝒰.u β))))
      (fun β k => V.𝔸.val i (V.ι (𝒰.u β k))) a b =
      infinitePlaceMult (fun β => z.val (ι₀ (P.matrixDet (𝒰.u β)))) (fun β k => z.val (ι₀ (𝒰.u β k))) a b := by
    congr 1
    · funext β
      rw [hG _ (hinImpl _ (.inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun β => ι₀ (P.matrixDet (𝒰.u β))) (Finset.mem_univ β))), ← hι,
        RingHom.comp_apply]
    · funext β k
      rw [hG _ (hinImpl _ (.inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) (Finset.mem_univ (β, k)))), ← hι,
        RingHom.comp_apply]
  obtain ⟨a', b', hfsImpl⟩ := hbound (V.F i) z
    (fun g hg => (hz g (hinImpl g (.inl hg))).1) a b
  have hu : ∀ β k, u β k ∈ univImage_41 := fun β k => hinImpl _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
    Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
  have hβ : ∀ β, z.val (A β).det ≠ 0 ∧ (∀ k, z.val (u β k) ≠ 0) ∧
      V.𝔸.val i c * z.val (A β).det = ((matrixSubmatrix_4 β).map (V.𝔸.val i)).det := fun β => by
    have hdA : z.val (A β).det = V.𝔸.val i (ι₁ (A β).det) := hG _ (hinImpl _ (.inr <| .inr <| .inr <| .inr <| .inl <|
      Finset.mem_image_of_mem (fun β => (A β).det) (Finset.mem_univ β)))
    refine ⟨by rw [hdA]; exact (h3 β).1, fun k => by rw [hG _ (hu β k)]; exact (h3 β).2 k, ?_⟩
    rw [hdA, ← (h4 β).2, ← hdetImpl, (h4 β).1]
  have hRingOfIntegersIdentity : ∀ β k, InfinitePlaceFinitePlaceCondition N₂ (z.val (u β k)) (fun a => (matrixSubmatrix_4 β).map (V.𝔸.val i) a k)
      (fun φ : Φ => ((rationalInProof_8.val i (X.ι φ) : ℚ) : V.F i))
      (fun φ a => ((rationalInProof_8.val i ((e *ᵥ X.coeffIdentity_2 X.D (φ : X.K)) (I a)) : ℚ) : V.F i)) := by
    intro β k
    have hx := hexpImpl (V.F i) z (fun g hg => (hz g (hinImpl g (.inr <| .inl hg))).1) (u β k)
      (Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((rationalInProof_8.val i (X.ι φ) : ℚ) : V.F i) := by
      funext φ
      rw [(h5 φ).2, hG _ (hinImpl _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (algebraMap X.K K₁) φ.2))]
    rw [hf] at hx
    refine arithmeticInProof_144 hx (fun a b => V.𝔸.val i (j (e (I a) b))) (fun a => ?_) (fun φ a => ?_)
    · rw [Matrix.map_apply, h7 β a k]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (hinImpl _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1)
          (Finset.mem_univ (β, k, b))))]
    · rw [h8Impl φ a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (hinImpl _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1)
          (Finset.mem_univ (φ, b))))]
  have hsum := hC (V.F i) B Φ (fun β => z.val (A β).det) (fun β k => z.val (u β k))
    (fun β => (matrixSubmatrix_4 β).map (V.𝔸.val i)) (V.𝔸.val i c) (fun φ => rationalInProof_8.val i (X.ι φ))
    (fun φ a => rationalInProof_8.val i ((e *ᵥ X.coeffIdentity_2 X.D (φ : X.K)) (I a))) E (2 * η * V.J i) (by simp) h2 hβ
    (fun φ => (h5 φ).1) hE (finSumFinEquivGt h6Impl I) hRingOfIntegersIdentity a' b'
  have hFinrankIdentity : ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ S.card * (ε' * V.J i) := by
    calc ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ ∑ _c ∈ S, ε' * V.J i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [hG _ (hinImpl _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
            Finset.mem_image_of_mem (algebraMap X.K K₁) hc)), ← (h9Impl c hc).2, numBoundInProof_3]
          exact (h9Impl c hc).1
      _ = S.card * (ε' * V.J i) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfVImpl] at expInProof_151
  rw [V.degree i] at hfsImpl hsum
  have hJ0Impl : 0 ≤ V.J i := hValues_5.trans h10Impl
  have k1Impl : (d : ℝ) * (n * (2 * η * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hη.le (by positivity : (0 : ℝ) ≤ d + n + 1)) hJ0Impl
    have h' : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) * V.J i = ε * V.J i := by rw [hAlgebraMapEqMapPow_2]
    linarith
  have k2Impl : (d : ℝ) * (S.card * (ε' * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hε'.le (by positivity : (0 : ℝ) ≤ d + S.card + 1)) hJ0Impl
    have h' : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) * V.J i = ε * V.J i := by rw [hCardEqFieldSimp]
    linarith
  have hOneBound_23 : ε / 2 * M₀ = d * |C| + d * N₁ + ε / 2 := by
    rw [valuesInProof_9]
    field_simp
  have k3 : ε / 2 * M₀ ≤ ε / 2 * V.J i := mul_le_mul_of_nonneg_left h10Impl (by positivity)
  have hMvPolynomialIdentity_5 : (d : ℝ) * C ≤ d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg d)
  have hdSImpl := mul_le_mul_of_nonneg_left hFinrankIdentity (Nat.cast_nonneg (α := ℝ) d)
  linarith [expInProof_151, hfsImpl, hsum, k1Impl, k2Impl, hOneBound_23, k3, hMvPolynomialIdentity_5, hdSImpl]

end Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
