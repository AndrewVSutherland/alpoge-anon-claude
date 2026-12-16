import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical Matrix

namespace MeasurableSpaceMeasureCondition_4

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem mapsEq {V : ValuationSubring K} (c : V) (w : W) : c • w = (c : K) • w := rfl

theorem algebraMapMemSubmodule {V : ValuationSubring K} (f : W →ₗ[K] W') {S : Set W} {T : Set W'}
    (h : ∀ y ∈ S, f y ∈ Submodule.span V T) {y : W} (hy : y ∈ Submodule.span V S) :
    f y ∈ Submodule.span V T := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [mapsEq, map_smul]; exact submoduleMembership_6 c.2 hy

theorem submoduleBound_85 {V : ValuationSubring K} {α : Type} (d : α → W) {S S' : Set α} (hS : S ⊆ S')
    {a a' : K} (ha' : a' ≠ 0) (h : a / a' ∈ V) :
    Submodule.span V ((fun f => a • d f) '' S) ≤ Submodule.span V ((fun f => a' • d f) '' S') := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : a • d f = (a / a') • (a' • d f) := by rw [smul_smul, div_mul_cancel₀ _ ha']
  show a • d f ∈ _
  rw [e]
  exact submoduleMembership_6 h (Submodule.subset_span ⟨f, hS hf, rfl⟩)


section Maps

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r n : ℕ}

theorem algebraMapIdentity_30 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

theorem sumEqAlgebraMap {α : Type} (A : Finset α) (c : α → Ω) (q : α → Fin r → Ω) :
    up K (∑ i ∈ A, c i • q i) = ∑ i ∈ A, algebraMap Ω K (c i) • up K (q i) := by
  ext j
  · simp [up, Finset.sum_apply, Prod.fst_sum, map_sum, Algebra.smul_def]
  · simp [up, Prod.snd_sum]

def inlInr_50 (π : Matrix (Fin n) (Fin r) Ω) : submoduleAddSubmonoid K r →ₗ[K] submoduleAddSubmonoid K n where
  toFun g := (π.map (algebraMap Ω K) *ᵥ g.1, g.2)
  map_add' g g' := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c g := by ext <;> simp [Matrix.mulVec_smul]

theorem inlInrEqAlgebraMap (π : Matrix (Fin n) (Fin r) Ω) (g : submoduleAddSubmonoid K r) :
    inlInr_50 π g = (π.map (algebraMap Ω K) *ᵥ g.1, g.2) := rfl

theorem inlInrIdentity_6 (π : Matrix (Fin n) (Fin r) Ω) (e : Fin r → Ω) : inlInr_50 π (up K e) = up K (π *ᵥ e) := by
  ext j
  · simp only [inlInrEqAlgebraMap, up]
    exact (RingHom.map_mulVec (algebraMap Ω K) π e j).symm
  · rfl

theorem matrixZModEqAlgebraMap_4 (κ : Fin r → Ω) (g : submoduleAddSubmonoid K r) : (matrixZMod κ g).1 = (algebraMap Ω K ∘ κ) ⬝ᵥ g.1 := by
  simp [matrixZMod, dotProduct, Algebra.smul_def]

theorem matrixZModIdentity_25 (π : Matrix (Fin n) (Fin r) Ω) {κ : Fin r → Ω} {κ' : Fin n → Ω} (h : κ' ᵥ* π = κ)
    (g : submoduleAddSubmonoid K r) : matrixZMod κ' (inlInr_50 π g) = matrixZMod κ g := by
  ext
  · rw [matrixZModEqAlgebraMap_4, matrixZModEqAlgebraMap_4, inlInrEqAlgebraMap, Matrix.dotProduct_mulVec, ← h]
    congr 1
    ext l
    exact (RingHom.map_vecMul (algebraMap Ω K) π κ' l).symm
  · rfl

end Maps
section FieldPointAbsoluteValueStrictData

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

def valuationEqOne_2 (b : FieldPointAbsoluteValueStrictData L t) : Ω := if 1 < b.1 t then t else 1

theorem maxIdentity_95 (b : FieldPointAbsoluteValueStrictData L t) : b.1 (valuationEqOne_2 b) = max 1 (b.1 t) := by
  unfold valuationEqOne_2
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.1 h)]

theorem valueNeZero_517 (ht : t ≠ 0) (b : FieldPointAbsoluteValueStrictData L t) : valuationEqOne_2 b ≠ 0 := by
  unfold valuationEqOne_2
  split_ifs <;> simp [ht]

theorem valuationEqMax_4 (ht : t ≠ 0) (b : FieldPointAbsoluteValueStrictData L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) :
    V.valuation (algebraMap Ω K (valuationEqOne_2 b)) = max 1 (V.valuation (algebraMap Ω K t)) := by
  rcases h with h | h
  · have h1 : V.valuation (algebraMap Ω K t) = 1 := by
      have hle := (V.valuation_le_one_iff _).2 (h t)
      have hinv := (V.valuation_le_one_iff _).2 (h t⁻¹)
      rw [map_inv₀, map_inv₀] at hinv
      have hNeInProof : V.valuation (algebraMap Ω K t) ≠ 0 := by simp [ht]
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.2 hNeInProof)).1 hinv)
    unfold valuationEqOne_2
    split_ifs <;> simp [h1]
  · unfold valuationEqOne_2
    split_ifs with hb
    · have hn : algebraMap Ω K t ∉ V := fun m => (not_le.2 hb) ((h t).1 m)
      rw [← V.valuation_le_one_iff, not_le] at hn
      exact (max_eq_right hn.le).symm
    · have hm := (V.valuation_le_one_iff _).2 ((h t).2 (not_lt.1 hb))
      simp [max_eq_left hm]

theorem generalPositionIffValuation (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] (V : ValuationSubring K) {τ : K}
    (hτ : V.valuation τ = max 1 (V.valuation (algebraMap Ω K t))) : GeneralPositionImpl (ringHomBound K t) V τ := by
  refine ((hG K V).2.2.2 (Fin 2) ![1, algebraMap Ω K t] τ ?_).2 ?_
  · intro h
    simpa using congrFun h 0
  · rw [hτ]
    simp [Fin.univ_succ]

theorem generalPosition_14 (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] (V : ValuationSubring K) {D : IsPrimeTrdegCondition K} {u τ : K}
    (hu : GeneralPositionImpl D V u) (hτ : GeneralPositionImpl (ringHomBound K t) V τ) (k : ℕ) : GeneralPositionImpl (D + (k : ℚ) • ringHomBound K t) V (u * τ ^ k) :=
  (((hG K V).2.1 D u hu).2.2.2 _ _ (((hG K V).2.2.1 _ τ k).1 hτ)).1

theorem uNeZero_3 (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] (V : ValuationSubring K) {D : IsPrimeTrdegCondition K} {u : K}
    (hu : GeneralPositionImpl D V u) : u ≠ 0 := ((hG K V).2.1 D u hu).1

theorem vMembership_39 (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : GeneralPositionImpl (idealInclusion s) V u) (i : ι) : s i / u ∈ V := by
  rw [← comapIffValuation_5 V (uNeZero_3 hG V hu), ((hG K V).2.2.2 ι s u hs).1 hu]
  exact Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)

theorem existsNeIffExistsMemEqSup (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : GeneralPositionImpl (idealInclusion s) V u) : ∃ i, s i ≠ 0 ∧ u / s i ∈ V := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    (fun i => V.valuation (s i))
  have hvImpl := ((hG K V).2.2.2 ι s u hs).1 hu
  rw [hi] at hvImpl
  have hsi : s i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at hvImpl
    exact uNeZero_3 hG V hu hvImpl
  exact ⟨i, hsi, (comapIffValuation_5 V hsi).1 hvImpl.le⟩

theorem placeEq {ρ : ℕ} {ν : FieldPointAbsoluteValueStrictData L t → (Fin ρ → Ω) → ℝ≥0} (h : SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin ρ → Ω)))
    (b : FieldPointAbsoluteValueStrictData L t) (c : Ω) (v : Fin ρ → Ω) : ν b (c • v) = b.1 c * ν b v := by
  obtain ⟨r, e, he, appendInProof_8⟩ := h.1 b
  exact appendInProof_8.smul c (he ▸ Submodule.mem_top)

end FieldPointAbsoluteValueStrictData
section ArithmeticCardConditionCarrier

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem generalPositionNeZero (hG : CharZeroIsHomogeneousCondition_2) [IsAlgClosed K] (ht : t ≠ 0) (b : FieldPointAbsoluteValueStrictData L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) (k : ℕ) :
    GeneralPositionImpl (ringHomBound K t) V (algebraMap Ω K (valuationEqOne_2 b)) ∧ (algebraMap Ω K (valuationEqOne_2 b) ^ k)⁻¹ ∈ V ∧
      algebraMap Ω K t ^ k / algebraMap Ω K (valuationEqOne_2 b) ^ k ∈ V ∧ algebraMap Ω K (valuationEqOne_2 b) ≠ 0 := by
  have hvImpl := valuationEqMax_4 ht b V h
  have h0 : algebraMap Ω K (valuationEqOne_2 b) ≠ 0 := by simp [valueNeZero_517 ht b]
  refine ⟨generalPositionIffValuation hG V hvImpl, ?_, ?_, h0⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, map_pow, hvImpl]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  · rw [← div_pow]
    exact pow_mem ((comapIffValuation_5 V h0).1 (hvImpl ▸ le_max_right _ _)) k

variable {ρ : ℕ} {ν : FieldPointAbsoluteValueStrictData L t → (Fin ρ → Ω) → ℝ≥0}

theorem powLeOne_9 (h : SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : FieldPointAbsoluteValueStrictData L t) {k : ℕ} {q : Fin ρ → Ω}
    (hq : ν b q ≤ max 1 (b.1 t) ^ k) : ν b ((valuationEqOne_2 b ^ k)⁻¹ • q) ≤ 1 := by
  have hpos : 0 < max 1 (b.1 t) ^ k := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k
  rw [placeEq h, map_inv₀, map_pow, maxIdentity_95]
  exact (inv_mul_le_iff₀ hpos).2 (by simpa using hq)

theorem powLeMax_11 (h : SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : FieldPointAbsoluteValueStrictData L t) (k : ℕ) {e : Fin ρ → Ω}
    (he : ν b e ≤ 1) : ν b (valuationEqOne_2 b ^ k • e) ≤ max 1 (b.1 t) ^ k := by
  rw [placeEq h, map_pow, maxIdentity_95]
  exact mul_le_of_le_one_right (by positivity) he

theorem algebraMapIdentity_269 (ht : t ≠ 0) (b : FieldPointAbsoluteValueStrictData L t) (k : ℕ) (u : K) (q : Fin ρ → Ω) :
    (u * algebraMap Ω K (valuationEqOne_2 b) ^ k) • up K ((valuationEqOne_2 b ^ k)⁻¹ • q) = u • up K q := by
  have h0 : algebraMap Ω K (valuationEqOne_2 b) ^ k ≠ 0 := pow_ne_zero _ (by simp [valueNeZero_517 ht b])
  rw [algebraMapIdentity_30, smul_smul, map_inv₀, map_pow, mul_assoc, mul_inv_cancel₀ h0, mul_one]

end ArithmeticCardConditionCarrier
section SubgroupCoreConditionCondition

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {n : ℕ}

theorem matrixIdentityEqAlgebraMap_6 {x : K} {A A' : Derivation ℤ K K} (hD : DerivationConstFilterParData L t x A A') (c : L) :
    matrixIdentity_10 A A' (algebraMap Ω K (t - algebraMap L Ω c)) = ((algebraMap Ω K (t - algebraMap L Ω c))⁻¹, 0) := by
  have hA : A (algebraMap Ω K (t - algebraMap L Ω c)) = 1 := by
    rw [map_sub, A.map_sub, hD.filterInProof_3, show algebraMap Ω K (algebraMap L Ω c) = coeffEqSupport Ω c from rfl, hD.const,
      sub_zero]
  have hA' : A' (algebraMap Ω K (t - algebraMap L Ω c)) = 0 := hD.vert _
  ext
  · show A _ / _ = _
    rw [hA, one_div]
  · show A' _ / _ = 0
    rw [hA', zero_div]

theorem matrixZModEqAlgebraMap_3 (κ' : Fin n → Ω) (a : K) (q : Fin n → Ω) :
    matrixZMod κ' (a • up K q) = (a * algebraMap Ω K (κ' ⬝ᵥ q), 0) := by
  ext
  · rw [matrixZModEqAlgebraMap_4, Prod.smul_fst]
    show (algebraMap Ω K ∘ κ') ⬝ᵥ (a • (algebraMap Ω K ∘ q)) = _
    rw [dotProduct_smul, RingHom.map_dotProduct, smul_eq_mul]
  · simp [matrixZMod, up]

theorem matrixZModEqAlgebraMap_2 {x : K} {A A' : Derivation ℤ K K} (hD : DerivationConstFilterParData L t x A A') (c : L)
    (h : t - algebraMap L Ω c ≠ 0) {p : Ω} (hp : p ≠ 0) (k : ℕ) (κ' : Fin n → Ω) {u : K} (hu : u ≠ 0)
    (a : K) (q : Fin n → Ω) : matrixZMod κ' (a • up K q) = ((a / u) * algebraMap Ω K
      (κ' ⬝ᵥ ((p ^ k)⁻¹ • q) * (t - algebraMap L Ω c))) •
        ((u * algebraMap Ω K p ^ k) • matrixIdentity_10 A A' (algebraMap Ω K (t - algebraMap L Ω c))) := by
  have hp' : algebraMap Ω K p ≠ 0 := by simpa using hp
  have h' : algebraMap Ω K (t - algebraMap L Ω c) ≠ 0 := (map_ne_zero _).2 h
  rw [matrixZModEqAlgebraMap_3, matrixIdentityEqAlgebraMap_6 hD c]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dotProduct_smul, map_mul, map_inv₀, map_pow]
    field_simp
  · simp

end SubgroupCoreConditionCondition
end MeasurableSpaceMeasureCondition_4

open MeasurableSpaceMeasureCondition_4 in
theorem sumBoundClosed : ArithmeticCondition_265 := by
  intro evalEqPow prodEqZero hG L Ω K _ _ _ _ _ t x hL hx A A' hD r n κ ν P G ι _ s IsOpenIsConnectedCondition MatrixPderivGtNotAndCases hs depInProof_133 π κ' ν' sumBound hle hκ differentiableOnEqExp
  have := hx.closed
  have ht : t ≠ 0 := fun h => hL.trans (h ▸ isAlgebraic_zero)
  have htc : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c h =>
    hL.trans (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  obtain ⟨k₀, hk⟩ := prodEqZero.redInProof_6 L Ω t hL (Fin n → Ω) ν' ⊤ sumBound
  obtain ⟨B, hB⟩ := hk k₀ le_rfl
  obtain ⟨Z, hZImpl⟩ := differentiableOnEqExp
  obtain ⟨Ψ, hΨ⟩ := depInProof_133.log
  have hU := fun V : ValuationSubring K => prodEqZero.under L Ω t hL K V
  refine ⟨P.image (π *ᵥ ·), G.image (inlInr_50 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • inlInr_50 π g) ∪
    (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1), k₀, sumBound, ?_, depInProof_133.flat, ?_⟩
  · intro b V hV
    obtain ⟨u, θ, y, hu, hθ, hy, hyV, p, hFinrankEqBy, ⟨c, p₀, hp₀, rfl⟩, w, hspanImpl⟩ := depInProof_133.shape b V hV
    obtain ⟨hSLeUniv, hinv, mulIdentity_19, inlInProof_57⟩ := generalPositionNeZero hG ht b V ((hU V).2 b hV) k₀
    have hu0 := uNeZero_3 hG V hu
    set τ := algebraMap Ω K (valuationEqOne_2 b) with hτ
    let ψ : submoduleAddSubmonoid K r →ₗ[K] submoduleAddSubmonoid K n := τ ^ k₀ • inlInr_50 π
    have hψ : ∀ g, ψ g = τ ^ k₀ • inlInr_50 π g := fun g => rfl
    set G' := G.image (inlInr_50 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • inlInr_50 π g) ∪
      (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1) with hG'
    have hgen : ∀ g ∈ G, ψ g ∈ (G' : Set (submoduleAddSubmonoid K n)) := by
      intro g hg
      rw [hψ, hτ]
      unfold valuationEqOne_2
      split_ifs
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      · rw [map_one, one_pow, one_smul]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
    have elimPos : ∀ g ∈ Submodule.span V (G : Set (submoduleAddSubmonoid K r)), ψ g ∈ Submodule.span V (G' : Set (submoduleAddSubmonoid K n)) :=
      fun g hg => algebraMapMemSubmodule ψ (fun g hg => Submodule.subset_span (hgen g hg)) hg
    refine ⟨u * τ ^ k₀, θ, y, generalPosition_14 hG V hu hSLeUniv k₀, hθ, hy, hyV, π *ᵥ (c • p₀), (hle b _).trans hFinrankEqBy,
      ⟨c, π *ᵥ p₀, Finset.mem_image_of_mem _ hp₀, Matrix.mulVec_smul π c p₀⟩,
      τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), ?_⟩
    have e1 : ∀ e, ψ (u • up K e) = (u * τ ^ k₀) • up K (π *ᵥ e) := fun e => by
      rw [hψ, map_smul, inlInrIdentity_6, smul_smul, mul_comm]
    have e2 : ψ ((u / y) • up K (c • p₀)) = (u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)) := by
      rw [hψ, map_smul, inlInrIdentity_6, smul_smul]
      congr 1
      ring
    have e3Impl : ψ (w, u * θ * y) = (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y) := by
      rw [hψ, inlInrEqAlgebraMap]
      ext
      · rfl
      · simp only [Prod.smul_snd, smul_eq_mul]
        ring
    apply le_antisymm
    · rw [Submodule.span_le]
      have hT : ∀ g ∈ Submodule.span V (G : Set (submoduleAddSubmonoid K r)), ψ g ∈ Submodule.span V
          ((fun e => (u * τ ^ k₀) • up K e) '' {v | ν' b v ≤ 1} ∪
            {(u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)),
              (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y)}) := by
        intro g hg
        rw [hspanImpl] at hg
        refine algebraMapMemSubmodule ψ ?_ hg
        rintro g (⟨e, he, rfl⟩ | hg)
        · rw [e1]
          exact Submodule.subset_span (Or.inl ⟨π *ᵥ e, (hle b e).trans he, rfl⟩)
        · rcases hg with rfl | rfl
          · rw [e2]
            exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · rw [e3Impl]
            exact Submodule.subset_span (Or.inr (Or.inr rfl))
      intro g hg
      rw [hG', Finset.coe_union, Finset.coe_union] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : inlInr_50 π g₀ = (τ ^ k₀)⁻¹ • ψ g₀ := by
          rw [hψ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ inlInProof_57), one_smul]
        rw [SetLike.mem_coe, e]
        exact submoduleMembership_6 hinv (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : algebraMap Ω K t ^ k₀ • inlInr_50 π g₀ = (algebraMap Ω K t ^ k₀ / τ ^ k₀) • ψ g₀ := by
          rw [hψ, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ inlInProof_57)]
        rw [SetLike.mem_coe, e]
        exact submoduleMembership_6 mulIdentity_19 (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have coeffInProof_55 := (Finset.mem_product.1 hq).1
        have e : s i • up K q = (s i / u) • ((u * τ ^ k₀) • up K ((valuationEqOne_2 b ^ k₀)⁻¹ • q)) := by
          rw [algebraMapIdentity_269 ht b k₀ u q, smul_smul, div_mul_cancel₀ _ hu0]
        rw [SetLike.mem_coe, e]
        exact submoduleMembership_6 (vMembership_39 hG V hs hu i) (Submodule.subset_span (Or.inl
          ⟨_, powLeOne_9 sumBound b ((hB b).1 q coeffInProof_55).2, rfl⟩))
    · rw [Submodule.span_le]
      rintro g (⟨e, he, rfl⟩ | hg)
      · obtain ⟨i₀, hi₀, minimalPeriodInProof⟩ := existsNeIffExistsMemEqSup hG V hs hu
        obtain ⟨a, ha, hae⟩ := (hB b).2 (valuationEqOne_2 b ^ k₀ • e) Submodule.mem_top (powLeMax_11 sumBound b k₀ he)
        have hsum : (u * τ ^ k₀) • up K e =
            ∑ q ∈ B, algebraMap Ω K (a q) • ((u / s i₀) • (s i₀ • up K q)) := by
          simp_rw [smul_smul (u / s i₀), div_mul_cancel₀ _ hi₀, smul_comm _ u, ← Finset.smul_sum,
            ← sumEqAlgebraMap, ← hae, algebraMapIdentity_30, smul_smul, map_pow]
          rfl
        show (u * τ ^ k₀) • up K e ∈ _
        rw [hsum]
        refine Submodule.sum_mem _ fun q hq => submoduleMembership_6 (hV _ (ha q)) (submoduleMembership_6 minimalPeriodInProof ?_)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(q, i₀), Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, rfl⟩)))
      · rcases hg with rfl | rfl
        · rw [SetLike.mem_coe, ← e2]
          exact elimPos _ (hspanImpl ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [SetLike.mem_coe, ← e3Impl]
          exact elimPos _ (hspanImpl ▸ Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine ⟨Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)), ?_⟩
    intro V hV u' hu' g hg
    obtain ⟨b, hb⟩ := (hU V).1.1 hV
    obtain ⟨u, hu⟩ := (hG K V).1 (idealInclusion s)
    obtain ⟨hSLeUniv, hinv, mulIdentity_19, inlInProof_57⟩ := generalPositionNeZero hG ht b V ((hU V).2 b hb) k₀
    have hu0 := uNeZero_3 hG V hu
    have hCoeffEqHu := uNeZero_3 hG V hu'
    set τ := algebraMap Ω K (valuationEqOne_2 b) with hτ
    have hgen := generalPosition_14 hG V hu hSLeUniv k₀
    have hvImpl : V.valuation u' = V.valuation (u * τ ^ k₀) := (((hG K V).2.1 _ _ hgen).2.2.1 u').1 hu'
    have hscImpl : ∀ (a : K) (S : Set K), S ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) →
        a / (u * τ ^ k₀) ∈ V → Submodule.span V ((fun f => a • matrixIdentity_10 A A' f) '' S) ≤
          Submodule.span V ((fun f => u' • matrixIdentity_10 A A' f) ''
            ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)))) := by
      intro a S hS ha
      refine submoduleBound_85 _ hS hCoeffEqHu ?_
      have hm : u * τ ^ k₀ / u' ∈ V := (comapIffValuation_5 V hCoeffEqHu).1 hvImpl.ge
      have e : a / u' = a / (u * τ ^ k₀) * (u * τ ^ k₀ / u') := by
        field_simp
      rw [e]
      exact mul_mem ha hm
    have hImageEqBy : (Ψ : Set K) ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [matrixZModIdentity_25 π hκ]
      refine hscImpl u _ hImageEqBy ?_ (hΨ V hV u hu g₀ hg₀)
      rw [div_mul_cancel_left₀ hu0]
      exact hinv
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [← matrixZModIdentity_6, map_smul, matrixZModIdentity_6, matrixZModIdentity_25 π hκ]
      refine hscImpl (algebraMap Ω K t ^ k₀ * u) _ hImageEqBy ?_ ?_
      · rw [mul_comm (algebraMap Ω K t ^ k₀) u, mul_div_mul_left _ _ hu0]
        exact mulIdentity_19
      · refine algebraMapMemSubmodule (algebraMap Ω K t ^ k₀ • (LinearMap.id : (K × K) →ₗ[K] K × K)) ?_
          (hΨ V hV u hu g₀ hg₀)
        rintro _ ⟨f, hf, rfl⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have coeffInProof_55 := (Finset.mem_product.1 hq).1
      obtain ⟨c, submoduleMatrix_215, hc⟩ := hZImpl b
      have hm := hc _ (powLeOne_9 sumBound b ((hB b).1 q coeffInProof_55).2)
      rw [matrixZModEqAlgebraMap_2 hD c (htc c) (valueNeZero_517 ht b) k₀ κ' hu0 (s i) q]
      refine submoduleMembership_6 (mul_mem (vMembership_39 hG V hs hu i) (hb _ hm)) ?_
      refine hscImpl (u * τ ^ k₀) {algebraMap Ω K (t - algebraMap L Ω c)} ?_ ?_ (Submodule.subset_span ⟨_, rfl, rfl⟩)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ submoduleMatrix_215)
      · rw [div_self (mul_ne_zero hu0 (pow_ne_zero _ inlInProof_57))]
        exact one_mem V

end Arithmetic.Parshin.CanonicalClassInequality
