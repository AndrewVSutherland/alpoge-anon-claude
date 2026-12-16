module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldCondition3
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldCondition2

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.SubfieldAlgebraMapCondition
open Dual IntermediateField
open scoped NNReal

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F]

theorem yMemSubfield_2 (K : Subfield F) (hK : adjoin AlgebraicClosureCarrier (K : Set F) = ⊤) (y : F) :
    ∃ C : Finset AlgebraicClosureCarrier, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicClosureCarrier F '' C) := by
  classical
  have mono : ∀ {C C' : Finset AlgebraicClosureCarrier}, C ⊆ C' → Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicClosureCarrier F '' C) ≤
      Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicClosureCarrier F '' C') := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))
  let S : Subfield F :=
    { carrier := {y | ∃ C : Finset AlgebraicClosureCarrier, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicClosureCarrier F '' C)}
      mul_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', mul_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      one_mem' := ⟨∅, one_mem _⟩
      add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', add_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := fun ⟨C, hC⟩ => ⟨C, neg_mem hC⟩
      inv_mem' := fun _ ⟨C, hC⟩ => ⟨C, inv_mem hC⟩ }
  have hle : Subfield.closure (Set.range (algebraMap AlgebraicClosureCarrier F) ∪ (K : Set F)) ≤ S := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · intro y hy
      exact ⟨∅, Subfield.subset_closure (Or.inl hy)⟩
  have hy : y ∈ (adjoin AlgebraicClosureCarrier (K : Set F)).toSubfield := by rw [hK]; trivial
  rw [adjoin_toSubfield] at hy
  exact hle hy

def KaehlerDifferentialCondition_3 (v : Valuation F ℝ≥0) (K : Subfield F) (ω : Ω[F⁄AlgebraicClosureCarrier]) : Prop :=
  ∃ (n : ℕ) (c k : Fin n → F), (∀ i, v (c i) ≤ 1) ∧ (∀ i, k i ∈ K ∧ v (k i) ≤ 1) ∧
    ω = ∑ i, c i • KaehlerDifferential.D AlgebraicClosureCarrier F (k i)

section KaehlerDifferentialCondition_3
variable {v : Valuation F ℝ≥0} {K : Subfield F}

theorem KaehlerDifferentialCondition_3.aevalIff : KaehlerDifferentialCondition_3 v K 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem KaehlerDifferentialCondition_3.totalDegreeEqC {k : F} (hk : k ∈ K) (hvImpl : v k ≤ 1) :
    KaehlerDifferentialCondition_3 v K (KaehlerDifferential.D AlgebraicClosureCarrier F k) :=
  ⟨1, fun _ => 1, fun _ => k, fun _ => by simp, fun _ => ⟨hk, hvImpl⟩, by simp⟩

theorem KaehlerDifferentialCondition_3.add {ω ω' : Ω[F⁄AlgebraicClosureCarrier]} (h : KaehlerDifferentialCondition_3 v K ω) (h' : KaehlerDifferentialCondition_3 v K ω') :
    KaehlerDifferentialCondition_3 v K (ω + ω') := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  obtain ⟨n', c', k', hc', hk', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append k k', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hk, hk']
  · simp [Fin.sum_univ_add]

theorem KaehlerDifferentialCondition_3.smul {ω : Ω[F⁄AlgebraicClosureCarrier]} {a : F} (ha : v a ≤ 1) (h : KaehlerDifferentialCondition_3 v K ω) :
    KaehlerDifferentialCondition_3 v K (a • ω) := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  refine ⟨n, fun i => a * c i, k, fun i => ?_, hk, ?_⟩
  · rw [v.map_mul]; exact mul_le_one₀ ha zero_le' (hc i)
  · simp [Finset.smul_sum, mul_smul]

theorem KaehlerDifferentialCondition_3.intermediateFieldGt {ω ω' : Ω[F⁄AlgebraicClosureCarrier]} (h : KaehlerDifferentialCondition_3 v K ω) (h' : KaehlerDifferentialCondition_3 v K ω') :
    KaehlerDifferentialCondition_3 v K (ω - ω') := by
  rw [sub_eq_add_neg, ← neg_one_smul F ω']
  exact h.add (h'.smul (by simp))

theorem kaehlerDifferentialBound {L' : Subfield AlgebraicClosureCarrier} {y : F}
    (hy : y ∈ Subring.closure ((AlgHom.id AlgebraicClosureCarrier F) '' {x ∈ K | v (AlgHom.id AlgebraicClosureCarrier F x) ≤ 1} ∪
      (Algebra.ofId AlgebraicClosureCarrier F) '' {c ∈ L' | v (Algebra.ofId AlgebraicClosureCarrier F c) ≤ 1})) :
    v y ≤ 1 ∧ KaehlerDifferentialCondition_3 v K (KaehlerDifferential.D AlgebraicClosureCarrier F y) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨x, ⟨hxK, hxv⟩, rfl⟩ | ⟨c, ⟨-, hcvImpl⟩, rfl⟩
    · simp only [AlgHom.id_apply] at hxv ⊢
      exact ⟨hxv, KaehlerDifferentialCondition_3.totalDegreeEqC hxK hxv⟩
    · simp only [Algebra.ofId_apply] at hcvImpl ⊢
      exact ⟨hcvImpl, by rw [Derivation.map_algebraMap]; exact KaehlerDifferentialCondition_3.aevalIff⟩
  | zero => exact ⟨by simp, by rw [map_zero]; exact KaehlerDifferentialCondition_3.aevalIff⟩
  | one => exact ⟨by simp, by rw [Derivation.map_one_eq_zero]; exact KaehlerDifferentialCondition_3.aevalIff⟩
  | add x y _ _ hx hy =>
    exact ⟨(v.map_add x y).trans (max_le hx.1 hy.1), by rw [map_add]; exact hx.2.add hy.2⟩
  | neg x _ hx =>
    exact ⟨by rw [v.map_neg]; exact hx.1, by rw [map_neg, ← neg_one_smul F]; exact hx.2.smul (by simp)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by rw [v.map_mul]; exact mul_le_one₀ hx.1 zero_le' hy.1, ?_⟩
    rw [Derivation.leibniz]
    exact (hy.2.smul hx.1).add (hx.2.smul hy.1)

end KaehlerDifferentialCondition_3

theorem detLeOne_3 (v : Valuation F ℝ≥0) {g : ℕ} (a : Matrix (Fin g) (Fin g) F)
    (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;>
    simp only [one_smul, Units.neg_smul, Valuation.map_neg, map_prod] <;>
    exact Finset.prod_le_one fun i _ => h _ _

theorem oneBound_302 (v : Valuation F ℝ≥0) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, 1 ≤ v (f i) := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have := v.map_sum_lt one_ne_zero hNeInProof
  rw [h, v.map_one] at this
  exact lt_irrefl _ this

theorem smulSmulEq {g : ℕ} (φ : F) (x : Fin g → F) : natDegreeIdentity AlgebraicClosureCarrier φ x = φ • natDegreeIdentity AlgebraicClosureCarrier 1 x := by
  simp [natDegreeIdentity]

theorem hnormUnfold (facts : DualDualConeConditionFreeRingData) (locInProof_62 : SubfieldAlgebraMapCondition_2) (hA : SubfieldCondition_4) (hD : SubfieldCondition_5) :
    SubfieldAlgebraMapCondition := by
  intro F _ _ s v g φ x L K π t hL hSpanEqBy hLK hlev hadj hOneIdentity_17 hxK hx hφ hnorm
  classical
  unfold CharZeroCondition_2 at hlev
  obtain ⟨hOverBound, T, ψ, hT, hform, rfl⟩ := hnorm
  have hconst : ∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c := hOverBound.const
  have hByIdentity_694 : CharZeroCondition_2 s s.v L π := by
    refine ⟨hSpanEqBy, hlev.2.1, hlev.2.2.1, fun c hc hc0 => ?_⟩
    obtain ⟨n, hn⟩ := hlev.2.2.2 _ (hLK c hc) ((map_ne_zero (algebraMap AlgebraicClosureCarrier F)).2 hc0)
    exact ⟨n, by rw [← hconst]; exact hn⟩
  choose C hC using fun j => yMemSubfield_2 K hadj (T j)
  obtain ⟨L', π', hCardinalIdentity_2, hLogEqBy_114, hInsert⟩ := hA s L π (Finset.univ.biUnion C) hByIdentity_694
  have fderivInProof_21 : AlgebraMapCondition_9 s v := by
    refine ⟨hconst, fun y => ?_⟩
    obtain ⟨K₀, π₀, hy, -, -, -, hK₀⟩ := hOverBound.level {y}
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨n, hn⟩ := hK₀ y (hy (Finset.mem_coe.2 (Finset.mem_singleton_self y))) hy0
    exact ⟨π₀ ^ n, by rw [hn, map_zpow₀]⟩
  have transcendentalAlgebraMap_9 : LeadInlCarrier s v (AlgHom.id AlgebraicClosureCarrier F) (Algebra.ofId AlgebraicClosureCarrier F) := by
    intro n y hy e
    have := hy e
    simp only [AlgHom.id_apply, Algebra.ofId_apply, hconst] at this ⊢
    rw [← this]
    congr 1
    simp [Algebra.smul_def, mul_comm]
  have ha : filterInProof_3 v (AlgHom.id AlgebraicClosureCarrier F) = v := Valuation.ext fun _ => rfl
  have hb : filterInProof_3 v (Algebra.ofId AlgebraicClosureCarrier F) = s.v := Valuation.ext fun c => hconst c
  obtain ⟨-, hValuationIdentity⟩ := locInProof_62 F AlgebraicClosureCarrier F (AlgHom.id AlgebraicClosureCarrier F) (Algebra.ofId AlgebraicClosureCarrier F) s v fderivInProof_21 L K L' π π' transcendentalAlgebraMap_9 hL hSpanEqBy
    hLK (fun c hc => hCardinalIdentity_2 hc) (by rw [ha]; exact hlev) (by rw [hb]; exact hInsert)
  have hspanImpl : ∀ j, KaehlerDifferentialCondition_3 v K (KaehlerDifferential.D AlgebraicClosureCarrier F (T j)) := by
    intro j
    have hmem : T j ∈ Subfield.closure ((AlgHom.id AlgebraicClosureCarrier F) '' K ∪ (Algebra.ofId AlgebraicClosureCarrier F) '' L') := by
      refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) (hC j)
      · intro y hy; exact ⟨y, hy, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, hLogEqBy_114 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩), rfl⟩
    obtain ⟨p, hp, q, hq, hq1Impl, hpq⟩ := hValuationIdentity (T j) hmem (hT.mem j)
    have hp' := kaehlerDifferentialBound hp
    have hq' := kaehlerDifferentialBound hq
    have hq0Impl : q ≠ 0 := fun h => by simp [h] at hq1Impl
    have hD : KaehlerDifferential.D AlgebraicClosureCarrier F (T j) =
        q⁻¹ • (KaehlerDifferential.D AlgebraicClosureCarrier F p - T j • KaehlerDifferential.D AlgebraicClosureCarrier F q) := by
      rw [← hpq, Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq0Impl, one_smul]
    rw [hD]
    exact (hp'.2.intermediateFieldGt (hq'.2.smul (hT.mem j))).smul (by rw [map_inv₀, hq1Impl, inv_one])
  choose n c k hc hk hbalanced using hspanImpl
  have hexpImpl : natDegreeIdentity AlgebraicClosureCarrier 1 T = ∑ r : (∀ j, Fin (n j)), (∏ j, c j (r j)) • natDegreeIdentity AlgebraicClosureCarrier 1 (fun j => k j (r j)) := by
    simp only [natDegreeIdentity, one_smul]
    rw [show (fun i => KaehlerDifferential.D AlgebraicClosureCarrier F (T i)) =
      fun i => ∑ m, c i m • KaehlerDifferential.D AlgebraicClosureCarrier F (k i m) from funext hbalanced]
    have key := (exteriorPower.ιMulti F g (M := Ω[F⁄AlgebraicClosureCarrier])).toMultilinearMap.map_sum
      (fun i m => c i m • KaehlerDifferential.D AlgebraicClosureCarrier F (k i m))
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (exteriorPower.ιMulti F g (M := Ω[F⁄AlgebraicClosureCarrier])).toMultilinearMap.map_smul_univ _ _
  have hjacImpl : ∀ r : (∀ j, Fin (n j)), ∃ J : F, v J ≤ 1 ∧
      natDegreeIdentity AlgebraicClosureCarrier 1 (fun j => k j (r j)) = J • natDegreeIdentity AlgebraicClosureCarrier 1 T := by
    intro r
    choose a ha hDa using fun i => hT.span (k i (r i)) (hk i (r i)).2
    refine ⟨(Matrix.of a).det, detLeOne_3 v _ fun i j => ha i j, ?_⟩
    rw [(facts.dualInProof_6 AlgebraicClosureCarrier F g T).1 1 _ (Matrix.of a) hDa, one_mul, smulSmulEq]
  choose J hJvImpl hJImpl using hjacImpl
  have h1 : natDegreeIdentity AlgebraicClosureCarrier 1 T ≠ 0 := (facts.dualInProof_6 AlgebraicClosureCarrier F g T).2.1.1 hT.basis.1
  have hsum : ∑ r, (∏ j, c j (r j)) * J r = 1 := by
    have h2 : natDegreeIdentity AlgebraicClosureCarrier 1 T = (∑ r, (∏ j, c j (r j)) * J r) • natDegreeIdentity AlgebraicClosureCarrier 1 T := by
      conv_lhs => rw [hexpImpl]
      simp only [hJImpl, smul_smul, Finset.sum_smul]
    have h3 : (1 - ∑ r, (∏ j, c j (r j)) * J r) • natDegreeIdentity AlgebraicClosureCarrier 1 T = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h1)).symm
  obtain ⟨r, -, hr⟩ := oneBound_302 v Finset.univ _ hsum
  have hInlIdentity_7 : v (J r) = 1 := by
    refine le_antisymm (hJvImpl r) (hr.trans ?_)
    rw [v.map_mul]
    refine mul_le_of_le_one_left zero_le' ?_
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => hc j (r j)
  have hJ0Impl : J r ≠ 0 := fun h => by simp [h] at hInlIdentity_7
  have hf1 : natDegreeIdentity AlgebraicClosureCarrier 1 (fun j => k j (r j)) ≠ 0 := by rw [hJImpl r]; exact smul_ne_zero hJ0Impl h1
  have hfb : BijectiveOfRealCondition AlgebraicClosureCarrier (fun j => k j (r j)) :=
    ((facts.dualInProof_6 AlgebraicClosureCarrier F g x).2.2 hx).2.1 _ ((facts.dualInProof_6 AlgebraicClosureCarrier F g _).2.1.2 hf1)
  obtain ⟨ψ', hFactsDual, hψ'⟩ := hD facts.dualInProof_6 facts.dualInProof_13 F K g φ x (fun j => k j (r j)) hOneIdentity_17 hxK
    (fun j => (hk j (r j)).1) hfb
  have hT' : natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier (ψ / J r) (fun j => k j (r j)) := by
    rw [hform, smulSmulEq ψ T, smulSmulEq (ψ / J r), hJImpl r, smul_smul, div_mul_cancel₀ _ hJ0Impl]
  have hFactsIdentity : ψ' = ψ / J r := (((facts.dualInProof_6 AlgebraicClosureCarrier F g _).2.2 hfb).1 (natDegreeIdentity AlgebraicClosureCarrier φ x)).unique hψ' hT'
  have hx1 : natDegreeIdentity AlgebraicClosureCarrier 1 x ≠ 0 := (facts.dualInProof_6 AlgebraicClosureCarrier F g x).2.1.1 hx.1
  have hFacts_6 : ψ' ≠ 0 := by
    rintro h0
    rw [h0, smulSmulEq (0 : F), zero_smul, smulSmulEq φ x] at hψ'
    exact smul_ne_zero hφ hx1 hψ'
  obtain ⟨m, hm⟩ := hlev.2.2.2 ψ' hFactsDual hFacts_6
  refine ⟨m, ?_⟩
  rw [← hm, hFactsIdentity, map_div₀, hInlIdentity_7, div_one]

end Arithmetic.AbelianHeights.SmoothPlaces.SubfieldAlgebraMapCondition

namespace Arithmetic.AbelianHeights.SmoothPlaces

public theorem factsHnormUnfold : FilterConditionCondition_21 := fun facts locInProof_62 =>
  SubfieldAlgebraMapCondition.hnormUnfold facts locInProof_62 SubfieldAlgebraMapCondition.subfieldCondition_4 SubfieldAlgebraMapCondition.subfieldCondition_5

end Arithmetic.AbelianHeights.SmoothPlaces
