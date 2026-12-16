module
public import P.GaloisPrimeEstimates.ResidueVariableParts.PartGram
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv2
public import P.GaloisPrimeEstimates.ResidueVariableParts.MatrixConditionInr
public import P.GaloisPrimeEstimates.ResidueVariableParts.SubLeMatrix
public import P.GaloisPrimeEstimates.ResidueVariableParts.InrLeCard
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace FoldrConsHconeTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem inrEqZero_5 {sc' : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc' i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) {γ : ν} (hγ : ∀ τ', (γ, τ') ∉ inrInProof_2) :
    w.spanUniv_11 inrInProof_2 J γ = 0 := by
  funext X
  rw [Pi.zero_apply]
  unfold PairMemDomUpperData.spanUniv_11
  simp only [hγ, dif_neg, not_false_eq_true]
  exact ZeroFreeHalfPlane.spanEqZero_6 _

def scInProof_6 {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.AtTopMeasureCondition sc β q b) : w.AtTopMeasureCondition sc β q b' :=
  h ▸ J

theorem scEq {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.AtTopMeasureCondition sc β q b) : (scInProof_6 w h J).Y = J.Y := by
  subst h
  rfl

end FoldrConsHconeTheory

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem FamImpl.partEqZero {sc sc' : UltrafilterTendstoAtTopRepData} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc' i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ sc'.T)
    (hScIdentity_10 : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, MeasurableCondition sc.n (a i)) (hε : inrInProof_2.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * inrInProof_2.card * sc'.e ≤ sc.e) (logSc : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (inrInProof_2.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.algebraMapInProof * (inrInProof_2.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (hPrimrecSuccIdentity : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o, (∀ γ X, Λ.part γ X = w.spanUniv_11 inrInProof_2 J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ inrInProof_2) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, rangeIoi_11 sc a γ = rangeIoi_11 sc' a γ := fun γ => by simp only [rangeIoi_11, hn]
  have hfg : ∀ γ, rangeIoi_15 sc a γ = rangeIoi_15 sc' a γ := fun γ => by simp only [rangeIoi_15, hn]
  have hT0Impl : 0 ≤ sc.T := by have := sc.tEqLeSelfPowLe; linarith
  refine ⟨{ part := fun γ => w.spanUniv_11 inrInProof_2 J γ
            eqv := fun γ => ?_
            topInProof_2 := fun γ X hX => FoldrConsHconeTheory.matrixConditionInr w inrInProof_2 ha0 J hc ho γ hX
            fix := fun γ X hX => ?_
            submoduleZMod_16 := fun X hX => w.submoduleGt_25 hω inrInProof_2 ha0 hs J hScIdentity_10 hn hτ hY hε he logSc hN hG X hX
            hMatrixLeO := fun γ X hX => by rw [hfm]; exact FoldrConsHconeTheory.matrixInr_2 w inrInProof_2 ha0 J hc ho γ hX
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact FoldrConsHconeTheory.subLeMatrix_3 w inrInProof_2 ha0 J hc ho γ hX B
                (hB.trans (pow_le_pow_left₀ hT0Impl hT 2))
            gram := fun γ X hX => by rw [hfg]; exact FoldrConsHconeTheory.inrInProof_11 w inrInProof_2 ha0 J hc ho γ hX
            powEqFinrank := fun γ X hX => by
              rw [← hn, ← hY]
              exact FoldrConsHconeTheory.inrLeCard_2 w inrInProof_2 ha0 J hc ho γ hX hPrimrecSuccIdentity }, fun γ X => rfl,
    fun γ hγ => FoldrConsHconeTheory.inrEqZero_5 w inrInProof_2 J hγ⟩
  · intro g E hE
    unfold PairMemDomUpperData.spanUniv_11
    rw [spanIdentity_2]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact valueEqZero_4 g
  · intro g hg
    unfold PairMemDomUpperData.spanUniv_11
    rw [spanIdentity_2]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).fix X hX g hg
    · exact valueEqZero_4 g

open Classical in
def extendPos {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos SubmoduleMemPtsCondition 0 i.1 else 0

end PairMemDomUpperData

namespace FoldrConsHconeTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

open Classical in
def univImage_21 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) : Finset (ν × (L ≃ₐ[ℚ] L)) :=
  Finset.univ.image fun α => (pos α, σ)

theorem univImageIffPos {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (i : ν × (L ≃ₐ[ℚ] L)) :
    i ∈ univImage_21 pos σ ↔ ∃ α, (pos α, σ) = i := by
  classical
  unfold univImage_21
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem univImageEqCard {κ ν : Type} [Fintype κ] {pos : κ → ν} (hpos : Function.Injective pos)
    (σ : L ≃ₐ[ℚ] L) : (univImage_21 pos σ).card = Fintype.card κ := by
  classical
  unfold univImage_21
  rw [Finset.card_image_of_injective _ fun α α' h => hpos (congrArg Prod.fst h), Finset.card_univ]

theorem extendPosIdentity {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0) (α : κ) : PairMemDomUpperData.extendPos pos σ SubmoduleMemPtsCondition (pos α, σ) = SubmoduleMemPtsCondition α := by
  unfold PairMemDomUpperData.extendPos
  rw [if_pos rfl]
  exact hpos.extend_apply SubmoduleMemPtsCondition 0 α

theorem extendPosEqZero {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0) :
    ∀ i ∉ univImage_21 pos σ, PairMemDomUpperData.extendPos pos σ SubmoduleMemPtsCondition i = 0 := by
  intro i hi
  unfold PairMemDomUpperData.extendPos
  split_ifs with h
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    rintro ⟨α, hα⟩
    exact hi ((univImageIffPos pos σ i).2 ⟨α, Prod.ext hα h.symm⟩)
  · rfl

def algebraicNumbersExtendPos {tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.IntegralIdentityLogCondition fun α => AlgebraicNumbersImpl (pos α)) (α : κ) (p : ν × (L ≃ₐ[ℚ] L))
    (hp : (pos α, σ) = p) : w.AtTopMeasureCondition tEq p.2 (AlgebraicNumbersImpl p.1) (PairMemDomUpperData.extendPos pos σ SubmoduleMemPtsCondition p) := by
  subst hp
  exact scInProof_6 w (extendPosIdentity hpos σ SubmoduleMemPtsCondition α).symm (U.idealUpdateMembership α (AlgebraicNumbersImpl (pos α)) (hN α).2.1 (hN α).2.2)

def univImagePos {tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.IntegralIdentityLogCondition fun α => AlgebraicNumbersImpl (pos α)) :
    ∀ i : univImage_21 pos σ, w.AtTopMeasureCondition tEq i.1.2 (AlgebraicNumbersImpl i.1.1) (PairMemDomUpperData.extendPos pos σ SubmoduleMemPtsCondition i.1) := fun i =>
  algebraicNumbersExtendPos w U hpos hN ((univImageIffPos pos σ i.1).1 i.2).choose i.1 ((univImageIffPos pos σ i.1).1 i.2).choose_spec

theorem posEqAlgebraicNumbers {tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.IntegralIdentityLogCondition fun α => AlgebraicNumbersImpl (pos α)) (α : κ) (h : (pos α, σ) ∈ univImage_21 pos σ) :
    (univImagePos w U hpos hN ⟨(pos α, σ), h⟩).Y = (U.idealUpdateMembership α (AlgebraicNumbersImpl (pos α)) (hN α).2.1 (hN α).2.2).Y := by
  have key : ∀ (α' : κ) (hp : (pos α', σ) = (pos α, σ)),
      (algebraicNumbersExtendPos w U hpos hN α' (pos α, σ) hp).Y = (U.idealUpdateMembership α (AlgebraicNumbersImpl (pos α)) (hN α).2.1 (hN α).2.2).Y := by
    intro α' hp
    obtain rfl : α' = α := hpos (congrArg Prod.fst hp)
    exact scEq w _ _
  exact key _ _

end FoldrConsHconeTheory

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem NeZeroCardLogPartData.evalEqZero_3 {sc tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (hN : U.IntegralIdentityLogCondition fun α => AlgebraicNumbersImpl (pos α)) (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ tEq.T)
    (hScIdentity_10 : tEq.ω = sc.ω) (hn : tEq.n = sc.n) (hτ : tEq.τ = sc.τ) (hY : tEq.Y = sc.Y) (hT : sc.T ≤ tEq.T)
    (hs : ∀ α, MeasurableCondition sc.n (SubmoduleMemPtsCondition α)) (hε : Fintype.card κ * tEq.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * tEq.e ≤ sc.e) (logSc : Real.log (tEq.G / tEq.e) ≤ sc.T)
    (cardInProof_125 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.algebraMapInProof * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * tEq.G ≤ sc.G) {o : ℝ} (hPrimrecSuccIdentity : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * tEq.e * tEq.T ^ 2 ≤ o) :
    ∃ Λ : w.FamImpl sc ν AlgebraicNumbersImpl (extendPos pos σ SubmoduleMemPtsCondition) o,
      (∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun t α => X (pos α) t) →
        Λ.mvPolynomialEqAeval X = U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0 := by
  classical
  have hcard := FoldrConsHconeTheory.univImageEqCard (L := L) hpos σ
  have hs' : ∀ i, MeasurableCondition sc.n (extendPos pos σ SubmoduleMemPtsCondition i) := by
    intro i
    by_cases hi : i ∈ FoldrConsHconeTheory.univImage_21 pos σ
    · obtain ⟨α, rfl⟩ := (FoldrConsHconeTheory.univImageIffPos pos σ i).1 hi
      rw [FoldrConsHconeTheory.extendPosIdentity hpos σ SubmoduleMemPtsCondition α]
      exact hs α
    · rw [FoldrConsHconeTheory.extendPosEqZero pos σ SubmoduleMemPtsCondition i hi]
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hUnivImageEqBy : ∀ γ, γ ∉ Set.range pos → ∀ τ', (γ, τ') ∉ FoldrConsHconeTheory.univImage_21 pos σ := by
    intro γ hγ τ' hm
    obtain ⟨α, hα⟩ := (FoldrConsHconeTheory.univImageIffPos pos σ _).1 hm
    exact hγ ⟨α, congrArg Prod.fst hα⟩
  obtain ⟨Λ, nonnegativeLeMax, hzeroImpl⟩ := FamImpl.partEqZero w (FoldrConsHconeTheory.univImage_21 pos σ) (FoldrConsHconeTheory.extendPosEqZero pos σ SubmoduleMemPtsCondition)
    (FoldrConsHconeTheory.univImagePos w U hpos hN) hω hc hScIdentity_10 hn hτ hY hT hs' (by rw [hcard]; exact hε)
    (by rw [hcard]; exact he) logSc (by rw [hcard]; exact cardInProof_125) (by rw [hcard]; exact hG) hPrimrecSuccIdentity ho
  refine ⟨Λ, fun X hX => ?_, fun γ hγ => hzeroImpl γ (hUnivImageEqBy γ hγ)⟩
  set y : κ → w.W.M.F := fun α => (U.idealUpdateMembership α (AlgebraicNumbersImpl (pos α)) (hN α).2.1 (hN α).2.2).Y (X (pos α)) with hy
  haveI : w.W.IsDense := Ext.isDense w.toSubmoduleMaskElimMaskData.toExt
  have hXLeExp := (iffCardSubmoduleIndep (E := fun α => X (pos α))).1 hX
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hXLeExp.2 (x := y) fun α =>
    ⟨(U.idealUpdateMembership α (AlgebraicNumbersImpl (pos α)) (hN α).2.1 (hN α).2.2).topInProof_2 _ (hXLeExp.1 α),
      (U.idealUpdateMembership α (AlgebraicNumbersImpl (pos α)) (hN α).2.1 (hN α).2.2).fix _ (hXLeExp.1 α)⟩
  set f : ν → w.W.M.F := fun γ => w.spanUniv_11 (FoldrConsHconeTheory.univImage_21 pos σ) (FoldrConsHconeTheory.univImagePos w U hpos hN) γ (X γ)
    with hf
  have hfacInProof : ∀ α, f (pos α) = y α := by
    intro α
    have hlab : ∀ τ', ((pos α, τ') ∈ FoldrConsHconeTheory.univImage_21 pos σ ↔ τ' = σ) := by
      intro τ'
      rw [FoldrConsHconeTheory.univImageIffPos]
      constructor
      · rintro ⟨α', h'⟩
        exact (congrArg Prod.snd h').symm
      · rintro rfl
        exact ⟨α, rfl⟩
    show boxSum Finset.univ _ = y α
    refine (congrArg (boxSum Finset.univ) (funext fun τ' => ?_)).trans (?_ : boxSum Finset.univ
      (fun τ' : L ≃ₐ[ℚ] L => if τ' = σ then y α else 0) = y α)
    · by_cases h : τ' = σ
      · subst h
        rw [dif_pos ((hlab _).2 rfl), if_pos rfl, FoldrConsHconeTheory.posEqAlgebraicNumbers]
      · rw [dif_neg (fun h' => h ((hlab _).1 h')), if_neg h]
    have hK : ∀ τ' : L ≃ₐ[ℚ] L, (if τ' = σ then y α else 0) ∈ 𝒦 := by
      intro τ'
      split_ifs
      · exact hmem α
      · exact spanInProof_19.zero
    rw [ZeroFreeHalfPlane.spanIdentity_62 spanInProof_19 _ hK _ Finset.univ {σ} rfl (Finset.subset_univ _)
      (fun i _ hi => if_neg (by simpa using hi))]
    simp [boxSum]
  have hfK : ∀ γ, f γ ∈ 𝒦 := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      rw [hfacInProof]
      exact hmem α
    · rw [hf]
      simp only
      rw [FoldrConsHconeTheory.inrEqZero_5 w _ _ (hUnivImageEqBy γ hγ)]
      exact spanInProof_19.zero
  have hptImpl : Λ.mvPolynomialEqAeval X = boxSum Finset.univ f := by
    unfold FamImpl.mvPolynomialEqAeval
    simp only [nonnegativeLeMax, hf]
  rw [hptImpl, ZeroFreeHalfPlane.spanIdentity_62 spanInProof_19 f hfK _ Finset.univ (Finset.univ.image pos) rfl (Finset.subset_univ _)
    (fun γ _ hγ => ?_), ← ZeroFreeHalfPlane.spanIdentity_42 spanInProof_19 f hfK pos Finset.univ (fun i _ j _ h => hpos h)]
  · unfold NeZeroCardLogPartData.rationalPointEqOne
    exact congrArg _ (funext hfacInProof)
  · rw [hf]
    simp only
    have hr : γ ∉ Set.range pos := by
      rintro ⟨α, rfl⟩
      exact hγ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    rw [FoldrConsHconeTheory.inrEqZero_5 w _ _ (hUnivImageEqBy γ hr)]
    rfl

variable {w} in
def NeZeroCardLogPartData.ValuationCondition {tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) (sc : UltrafilterTendstoAtTopRepData) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.IntegralIdentityLogCondition fun α => AlgebraicNumbersImpl (pos α),
    ∃ Λ : w.FamImpl sc ν AlgebraicNumbersImpl (extendPos pos σ SubmoduleMemPtsCondition) o,
      (∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun t α => X (pos α) t) →
        Λ.mvPolynomialEqAeval X = U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem NeZeroCardLogPartData.algebIdentity {sc tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ tEq.T)
    (hScIdentity_10 : tEq.ω = sc.ω) (hn : tEq.n = sc.n) (hτ : tEq.τ = sc.τ) (hY : tEq.Y = sc.Y) (hT : sc.T ≤ tEq.T)
    (hs : ∀ α, MeasurableCondition sc.n (SubmoduleMemPtsCondition α)) (hε : Fintype.card κ * tEq.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * tEq.e ≤ sc.e) (logSc : Real.log (tEq.G / tEq.e) ≤ sc.T)
    (cardInProof_125 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.algebraMapInProof * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * tEq.G ≤ sc.G) {o : ℝ} (hPrimrecSuccIdentity : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * tEq.e * tEq.T ^ 2 ≤ o) :
    U.ValuationCondition sc o := by
  intro ν _ _ AlgebraicNumbersImpl _ pos hpos hN
  exact NeZeroCardLogPartData.evalEqZero_3 w U pos hpos hN hω hc hScIdentity_10 hn hτ hY hT hs hε he logSc cardInProof_125 hG hPrimrecSuccIdentity ho

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
