module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.CoefficientNets.ZModGt2
public import P.ResidueBoxFamilies.CoefficientNets.ZModGt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsElimInrSetoid
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

section addRightEmbeddingInProof

private theorem revIdentity_2 {Ψ : Type} {n : ℕ} (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) : artinLSeriesFilter_3 none i x p = x (p.1, Fin.rev p.2.1) := rfl

private theorem aevalIdentityIdentity_114 {Ψ : Type} {n : ℕ} (a : ℤ) (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) :
    artinLSeriesFilter_3 (some a) i x p = aevalIdentity_6 a (fun l => x (p.1, l)) p.2.1 := rfl

private theorem unfoldSetoidEq {Δ Δ' : Type} (X : MixedSampleSpace → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ γ γ', f γ = f γ' ↔ f' γ = f' γ') :
    entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => f' (X o)) :=
  leAntisymmSetoidBoundEq (fun _ _ e => (h _ _).mpr e) (fun _ _ e => (h _ _).mp e)

private theorem aevalIdentityEqZero_16 {m : ℕ} (a : ℤ) (Z : Fin (r + 1) → ℤ) (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0)
    (l : Fin (r + 1)) (hl : m < (l : ℕ)) : aevalIdentity_6 a Z l = 0 := by
  rw [ProjectiveLineCones.aevalIdentityEqUniv]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < l
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rw [hz k (by omega)]; simp

private theorem aevalIdentityEqZ_2 (a : ℤ) (Z : Fin (r + 1) → ℤ) : aevalIdentity_6 (-a) (aevalIdentity_6 a Z) = Z := by
  unfold aevalIdentity_6
  rw [Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, neg_add_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

private theorem aevalIdentityIdentity_109 {m : ℕ} (hm : m ≤ r) (a : ℤ) (Z : Fin (r + 1) → ℤ)
    (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0) (l' : Fin (m + 1)) :
    aevalIdentity_6 a (fun l => Z (Fin.castLE (Nat.succ_le_succ hm) l)) l' =
      aevalIdentity_6 a Z (Fin.castLE (Nat.succ_le_succ hm) l') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k =
      if h : k < r + 1 then ((k.choose (l' : ℕ) : ℤ) * a ^ (k - (l' : ℕ)) * Z ⟨k, h⟩) else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [ProjectiveLineCones.aevalIdentityEqUniv]
  trans ∑ k : Fin (m + 1), g k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < r + 1 := by have := k.2; omega
    rw [hg, dif_pos hk]; rfl
  trans ∑ k : Fin (r + 1), g k
  · rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [hg, dif_pos hk, hz ⟨k, hk⟩ (by show m < k; omega), mul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, dif_pos k.2]; rfl

variable {m : ℕ}

private theorem lowIffInl (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    T γ = T γ' ↔ castLESuccLeSucc_2 hm T γ = castLESuccLeSucc_2 hm T γ' := by
  constructor
  · intro h; funext p; simp only [castLESuccLeSucc_2, h]
  · intro h
    funext ⟨φ, l⟩
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have := congrFun h (φ, ⟨l, by omega⟩)
      simp only [castLESuccLeSucc_2] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this

private theorem revIdentityValRevGt {i : ℕ} (hi : i + m < r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ : Γ) :
    artinLSeriesFilter_3 none i (T γ) = fun _ => 0 := by
  funext p
  rw [revIdentity_2]
  apply hz
  have := p.2.2
  rw [Fin.val_rev]; omega

private theorem iffRevValRev_2 (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    artinLSeriesFilter_3 none (j + (r - m)) (T γ) = artinLSeriesFilter_3 none (j + (r - m)) (T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev l : Fin (r + 1)) : ℕ) ≤ j + (r - m) := by rw [Fin.val_rev]; omega
      have := congrFun h (φ, ⟨Fin.rev l, hp⟩)
      simpa only [revIdentity_2, Fin.rev_rev] using this
  · intro h
    funext p
    rw [revIdentity_2, revIdentity_2]
    apply h
    have := p.2.2
    rw [Fin.val_rev]; omega

private theorem iffRevValRev (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    artinLSeriesFilter_3 none j (castLESuccLeSucc_2 hm T γ) = artinLSeriesFilter_3 none j (castLESuccLeSucc_2 hm T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev (⟨l, by omega⟩ : Fin (m + 1)) : Fin (m + 1)) : ℕ) ≤ j := by
        rw [Fin.val_rev]; show m + 1 - ((l : ℕ) + 1) ≤ j; omega
      have := congrFun h (φ, ⟨Fin.rev ⟨l, by omega⟩, hp⟩)
      simp only [revIdentity_2, Fin.rev_rev, castLESuccLeSucc_2] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this
  · intro h
    funext p
    rw [revIdentity_2, revIdentity_2]
    simp only [castLESuccLeSucc_2]
    apply h
    have := p.2.2
    simp only [Fin.coe_castLE, Fin.val_rev]; omega

private theorem iffKeyAevalIdentity (hm : m ≤ r) {i : ℕ} (hi : i < m) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    artinLSeriesFilter_3 (some a) i (T γ) = artinLSeriesFilter_3 (some a) i (T γ') ↔
      artinLSeriesFilter_3 (some a) i (castLESuccLeSucc_2 hm T γ) = artinLSeriesFilter_3 (some a) i (castLESuccLeSucc_2 hm T γ') := by
  have key : ∀ γ φ (l' : Fin (m + 1)), aevalIdentity_6 a (fun l => castLESuccLeSucc_2 hm T γ (φ, l)) l' =
      aevalIdentity_6 a (fun l => T γ (φ, l)) (Fin.castLE (Nat.succ_le_succ hm) l') :=
    fun γ φ l' => aevalIdentityIdentity_109 hm a (fun l => T γ (φ, l)) (fun l h => hz γ φ l h) l'
  constructor
  · intro h
    funext ⟨φ, ⟨l', hl'⟩⟩
    simp only [aevalIdentityIdentity_114]
    rw [key, key]
    have := congrFun h (φ, ⟨Fin.castLE (Nat.succ_le_succ hm) l', by simpa using hl'⟩)
    simpa only [aevalIdentityIdentity_114] using this
  · intro h
    funext ⟨φ, ⟨l, hl⟩⟩
    have := congrFun h (φ, ⟨⟨l, by omega⟩, hl⟩)
    simp only [aevalIdentityIdentity_114] at this ⊢
    rw [key, key] at this
    have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
    rwa [hl'] at this

private theorem iffAevalIdentity {i : ℕ} (hi : m ≤ i) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    artinLSeriesFilter_3 (some a) i (T γ) = artinLSeriesFilter_3 (some a) i (T γ') ↔ T γ = T γ' := by
  constructor
  · intro h
    have ht : ∀ φ, aevalIdentity_6 a (fun l => T γ (φ, l)) = aevalIdentity_6 a (fun l => T γ' (φ, l)) := by
      intro φ; funext l
      by_cases hl : (l : ℕ) ≤ i
      · have := congrFun h (φ, ⟨l, hl⟩)
        simpa only [aevalIdentityIdentity_114] using this
      · rw [aevalIdentityEqZero_16 (m := m) a _ (fun l' h' => hz γ φ l' h') l (by omega),
          aevalIdentityEqZero_16 (m := m) a _ (fun l' h' => hz γ' φ l' h') l (by omega)]
    funext ⟨φ, l⟩
    have := congrFun (congrArg (aevalIdentity_6 (-a)) (ht φ)) l
    simpa only [aevalIdentityEqZ_2] using this
  · intro h; rw [h]

private theorem existsInlInr_3 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (r + 1) → ℤ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    ∃ 𝒦 : Set w.A.M.F, SmulBoxMatrixInfixlData 𝒦 ∧
      (∀ i, i < r → entropyFiltration w.A.toGaussianGeometry (fun o => artinLSeriesFilter_3 v i (T (X o))) ∈ 𝒦) ∧
      entropyFiltration w.A.toGaussianGeometry (fun o => T (X o)) ∈ 𝒦 := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Γ → (Φ × Fin (r + 1) → ℤ) ⊕ (Φ × Fin (r + 1) → ℤ), ∀ i γ, g i γ =
      if i < r then Sum.inl (fun p => if (p.2 : ℕ) ≤ i then revAevalIdentity v (fun l => T γ (p.1, l)) p.2 else 0)
      else Sum.inr (T γ) := ⟨_, fun _ _ => rfl⟩
  have hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b := by
    intro i j hij a b h
    rw [hgd, hgd] at h
    rw [hgd, hgd]
    by_cases hj : j < r
    · have hi : i < r := by omega
      simp only [hj, hi, ↓reduceIte, Sum.inl.injEq] at h ⊢
      funext p
      by_cases hp : (p.2 : ℕ) ≤ i
      · have := congrFun h p
        simp only [hp, show (p.2 : ℕ) ≤ j by omega, ↓reduceIte] at this ⊢
        exact this
      · simp only [hp, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Sum.inr.injEq] at h
      rw [h]
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := IsChainSetIntegralCongrFunTheory.existsElimInrSetoid (w := w) X hX g hg
  refine ⟨𝒦, spanInProof_19, fun i hi => ?_, ?_⟩
  · have e : entropyFiltration w.A.toGaussianGeometry (fun o => artinLSeriesFilter_3 v i (T (X o))) =
        entropyFiltration w.A.toGaussianGeometry (fun o => g i (X o)) := by
      refine unfoldSetoidEq (w := w) X (fun γ => artinLSeriesFilter_3 v i (T γ)) (fun γ => g i γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [hi, ↓reduceIte, Sum.inl.injEq]
      constructor
      · intro h; funext p
        by_cases hp : (p.2 : ℕ) ≤ i
        · simp only [hp, ↓reduceIte]; exact congrFun h (p.1, ⟨p.2, hp⟩)
        · simp only [hp, ↓reduceIte]
      · intro h; funext p
        have := congrFun h (p.1, p.2.1)
        simp only [p.2.2, ↓reduceIte] at this
        exact this
    rw [e]; exact hmem i
  · have e : entropyFiltration w.A.toGaussianGeometry (fun o => T (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => g r (X o)) := by
      refine unfoldSetoidEq (w := w) X (fun γ => T γ) (fun γ => g r γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [lt_irrefl, ↓reduceIte, Sum.inr.injEq]
    rw [e]; exact hmem r

end addRightEmbeddingInProof

theorem zModGt_36 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : FamImpl w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zMod_23 Z (T γ)) (evalIdentity_2 q' v ρ₀ Y) (famInProof_19 r v ρ₀ T) (ResidueFamilyEstimates.oneInProof sc 5) := by
  exact InjectiveIffBijectiveBijectiveTheory_2.zModGt_56 hscImpl v ρ₀ hρ Y T hT hq hΓ hnm

theorem zModGt_26 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : FamImpl w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zMod_23 Z (T γ)) (evalIdentity_2 q' v ρ₀ Y) (famInProof_14 ((r : ℝ≥0) + ρ₀) T) (ResidueFamilyEstimates.oneInProof sc 5) := by
  exact BijectiveRpowNonnegTheory.zModGt_46 hscImpl v ρ₀ hρ Y T hT hq hΓ hnm

theorem famInProof_43 {m : ℕ} (hm : m ≤ r) (a : ℤ) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    CondSuccCondition (famInProof_19 (w := w) r (some a) ρ₀ T)
      (famInProof_19 m (some a) (((r - m : ℕ) : ℝ≥0) + ρ₀) (castLESuccLeSucc_2 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, spanInProof_19, hmemU, hmemP⟩ := existsInlInr_3 (w := w) (some a) T X hX
  have hP : entropyFiltration w.A.toGaussianGeometry (fun o => T (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => castLESuccLeSucc_2 hm T (X o)) :=
    unfoldSetoidEq (w := w) X _ _ (lowIffInl hm T hz)
  have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range m) (Finset.Ico m r) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hk'; omega
  have hlo : boxSum (Finset.range m) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 (some a) i (T (X o))) =
      boxSum (Finset.range m)
        (fun j => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 (some a) j (castLESuccLeSucc_2 hm T (X o))) := by
    refine ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact unfoldSetoidEq (w := w) X _ _ (iffKeyAevalIdentity hm hj a T hz)
  have hhi : boxSum (Finset.Ico m r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 (some a) i (T (X o))) =
      ((r - m : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => T (X o)) := by
    rw [ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity
        (v := fun _ => entropyFiltration w.A.toGaussianGeometry (fun o => T (X o))) fun i hi => ?_,
      ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanEqCard spanInProof_19 hmemP, Nat.card_Ico]
    simp only [Finset.mem_Ico] at hi
    exact unfoldSetoidEq (w := w) X _ _ (iffAevalIdentity hi.1 a T hz)
  have hSpanRange : boxSum (Finset.range m)
      (fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 (some a) i (T (X o))) ∈ 𝒦 :=
    ZeroFreeHalfPlane.spanMemK spanInProof_19 _ fun i hi => hmemU i (by simp only [Finset.mem_range] at hi; omega)
  simp only [famInProof_19, famInProof_26, famInProof, spanRange_16]
  rw [hsplit, ZeroFreeHalfPlane.spanIdentity_58 spanInProof_19 hd fun i hi => hmemU i (by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega), hhi,
    RadialMetricAction.SmulBoxMatrixInfixlData.elimInProof spanInProof_19 hSpanRange (spanInProof_19.smul _ _ hmemP) (spanInProof_19.smul _ _ hmemP), RadialMetricAction.addIdentity_5, hlo, hP]
  exact (dist_self _).le

theorem famInProof_36 {m : ℕ} (hm : m ≤ r) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    CondSuccCondition (famInProof_19 (w := w) r none ρ₀ T) (famInProof_19 m none ρ₀ (castLESuccLeSucc_2 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, spanInProof_19, hmemU, -⟩ := existsInlInr_3 (w := w) none T X hX
  have hP : entropyFiltration w.A.toGaussianGeometry (fun o => T (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => castLESuccLeSucc_2 hm T (X o)) :=
    unfoldSetoidEq (w := w) X _ _ (lowIffInl hm T hz)
  have hsplit : Finset.range r =
      Finset.range (r - m) ∪ (Finset.range m).map (addRightEmbedding (r - m)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hk
      by_cases hk' : k < r - m
      · exact Or.inl hk'
      · exact Or.inr ⟨k - (r - m), by omega, by omega⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Finset.range (r - m)) ((Finset.range m).map (addRightEmbedding (r - m))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_map, addRightEmbedding_apply] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    omega
  have hmapImpl : boxSum ((Finset.range m).map (addRightEmbedding (r - m)))
      (fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 none i (T (X o))) =
      boxSum (Finset.range m) (fun j => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 none (j + (r - m)) (T (X o))) :=
    ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity_7 spanInProof_19 (addRightEmbedding (r - m)) fun i hi => hmemU _ (by
      simp only [Finset.mem_range] at hi; simp only [addRightEmbedding_apply]; omega)
  have hzeroImpl : boxSum (Finset.range (r - m)) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 none i (T (X o))) = 0 :=
    ArithmeticProofFramework.ResidueGeometry.spanEqZero_3 fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [revIdentityValRevGt (m := m) (i := i) (by omega) T hz]
      exact valueEqZero_20 _
  have hA : boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 none i (T (X o))) =
      boxSum (Finset.range m) (fun j => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 none j (castLESuccLeSucc_2 hm T (X o))) := by
    rw [hsplit, ZeroFreeHalfPlane.spanIdentity_58 spanInProof_19 hd fun i hi => hmemU i (by
        rw [← hsplit] at hi; simpa only [Finset.mem_range] using hi), hzeroImpl, RadialMetricAction.xIdentity, hmapImpl]
    refine ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact unfoldSetoidEq (w := w) X (fun γ => artinLSeriesFilter_3 none (j + (r - m)) (T γ))
      (fun γ => artinLSeriesFilter_3 none j (castLESuccLeSucc_2 hm T γ))
      fun γ γ' => (iffRevValRev_2 hm hj T hz γ γ').trans (iffRevValRev hm hj T hz γ γ').symm
  simp only [famInProof_19, famInProof_26, famInProof, spanRange_16]
  rw [hA, hP]
  exact (dist_self _).le

end ArtinLSeries.ShiftedCoefficientFamilies
