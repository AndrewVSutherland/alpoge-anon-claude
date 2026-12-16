import P.SiegelModularVarieties.LieNormalizers.Closed

set_option autoImplicit false
namespace OptimalSubvarieties
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (subMembershipSubalgebra : Set A → Prop)

def CardDimCondition : Prop := ∀ V, Subvariety X 𝓕 V → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, subMembershipSubalgebra Q ∧ Q ⊆ V) ∧
  ∀ S, subMembershipSubalgebra S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def ClosedConditionFormsCondition_2 : Prop := ∀ V S, Subvariety X 𝓕 V → IsLeast {S | subMembershipSubalgebra S ∧ V ⊆ S} S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
  (∀ Q ∈ 𝒬, Subvariety X 𝓕 Q ∧ Q ⊂ V) ∧ ∀ T, subMembershipSubalgebra T → dim X 𝓕 T + dim X 𝓕 V < dim X 𝓕 S → V ∩ T ⊆ ⋃₀ 𝒬

variable {X 𝓕 subMembershipSubalgebra} {R : A → A → Prop} {N : ℕ}
theorem Closed.intermediateFieldGt {W : Set A} (h : Closed X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem nMemUpperBounds (hb : IsGreatest (chains X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (chains X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.intermediateFieldGt⟩⟩
theorem dimBound_9 (hb : IsGreatest (chains X 𝓕 X) N) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le' fun _ ⟨c, a, b⟩ => le_csSup ⟨N, nMemUpperBounds hb W'⟩ ⟨c, a, fun i => ⟨(b i).1, (b i).2.trans h⟩⟩
theorem dimStrictBound (hb : IsGreatest (chains X 𝓕 X) N) {W W' : Set A} (hW : Subvariety X 𝓕 W) (hW' : Subvariety X 𝓕 W')
    (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ chains X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, nMemUpperBounds hb W⟩
  refine le_csSup ⟨N, nMemUpperBounds hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem integrableEqStep_3 (hb : IsGreatest (chains X 𝓕 X) N) {W S : Set A} (h : IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S) :
    defect X 𝓕 subMembershipSubalgebra W = dim X 𝓕 S - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 S) :=
    ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ dimBound_9 hb (h.2 ⟨a, b⟩)⟩
  rw [defect, this.csInf_eq]
theorem existsBddAboveDim (hb : IsGreatest (chains X 𝓕 X) N) {V P : Set A} (hP : Subvariety X 𝓕 P) (h : P ⊆ V) :
    ∃ W, Optimal X 𝓕 subMembershipSubalgebra V W ∧ P ⊆ W ∧ defect X 𝓕 subMembershipSubalgebra W ≤ defect X 𝓕 subMembershipSubalgebra P := by
  have valuationLePow : BddAbove (dim X 𝓕 '' {W | Subvariety X 𝓕 W ∧ W ⊆ V ∧ P ⊆ W ∧ defect X 𝓕 subMembershipSubalgebra W ≤ defect X 𝓕 subMembershipSubalgebra P}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (nMemUpperBounds hb W)⟩
  obtain ⟨W, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨P, by exact ⟨hP, h, subset_rfl, le_rfl⟩⟩) valuationLePow
  refine ⟨W, ⟨a, b, fun W' x y z => not_le.1 fun hn => ?_⟩, c, d⟩
  exact absurd (le_csSup valuationLePow ⟨W', ⟨x, z, c.trans y.subset, hn.trans d⟩, rfl⟩) (e ▸ not_le.2 (dimStrictBound hb a x y))

theorem ZilberPinkHolds.rootInProof_7 (h : ZilberPinkHolds X 𝓕 subMembershipSubalgebra R N) : CardDimCondition X 𝓕 subMembershipSubalgebra := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V hV => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | Optimal X 𝓕 subMembershipSubalgebra V W ∧ subMembershipSubalgebra W} ⊆ _),
    fun Q a => ⟨a.2, a.1.2.1⟩, fun S a b => ?_⟩
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := existsBddAboveDim (subMembershipSubalgebra := subMembershipSubalgebra) hb (h1 S a) b
  obtain ⟨T, hT⟩ := h2 W w1Impl.1
  rw [integrableEqStep_3 hb hT, integrableEqStep_3 hb (S := S) ⟨⟨a, subset_rfl⟩, fun _ x => x.2⟩] at submoduleExpSym
  refine ⟨W, ⟨w1Impl, ?_⟩, w2Impl⟩
  by_cases e : W = T
  · exact e ▸ hT.1.1
  · have := dimStrictBound hb w1Impl.1 (h1 T hT.1.1) (hT.1.2.ssubset_of_ne e)
    omega
theorem ZilberPinkHolds.ackInProof_3 (h : ZilberPinkHolds X 𝓕 subMembershipSubalgebra R N) (hR : ∀ p ∈ X, R p p) : ClosedConditionFormsCondition_2 X 𝓕 subMembershipSubalgebra := by
  obtain ⟨⟨h0, hc, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V S hV hS => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | Optimal X 𝓕 subMembershipSubalgebra V W ∧ W ≠ V} ⊆ _),
    fun Q a => ⟨a.1.1, a.1.2.1.ssubset_of_ne a.2⟩, fun T a b p hp => ?_⟩
  have sub : ∀ W, Closed X 𝓕 W → p ∈ W → isGaloisLeFinrank R {p} ⊆ W := fun W x y q ⟨p', z1Impl, z2Impl⟩ => hc W x ▸ ⟨p', z1Impl ▸ y, z2Impl⟩
  have hP := h0 p (hV.1.intermediateFieldGt hp.1)
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := existsBddAboveDim (subMembershipSubalgebra := subMembershipSubalgebra) hb hP (sub V hV.1 hp.1)
  obtain ⟨T', hT⟩ := h2 _ hP
  have := dimBound_9 hb (hT.2 ⟨a, sub T (h1 T a).1 hp.2⟩)
  refine ⟨W, ⟨w1Impl, fun e => ?_⟩, w2Impl ⟨p, rfl, hR p (hV.1.intermediateFieldGt hp.1)⟩⟩
  rw [e, integrableEqStep_3 hb hS, integrableEqStep_3 hb hT] at submoduleExpSym
  omega
end OptimalSubvarieties
