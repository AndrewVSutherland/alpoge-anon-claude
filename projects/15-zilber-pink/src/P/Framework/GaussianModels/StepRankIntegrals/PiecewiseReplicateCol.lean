module
public import P.Framework.GaussianModels.StepRankIntegrals.SubUZero
public import P.Framework.GaussianModels.StepRankIntegrals.IntegrableOnIoi

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
  {ρ κ ρ' κ' : Type}

namespace FilteredColumnSystem
def subInProof [DecidableEq ρ] (s : FilteredColumnSystem N ρ κ) (φ : ℝ) : FilteredColumnSystem N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => PartitionPath.zero, Sum.elim s.β fun _ => -φ⟩
def starIdentity (x : PartitionPath N) (β : ℝ) (x' : PartitionPath N) (β' : ℝ) : FilteredColumnSystem N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

private def fromColsElim (s : FilteredColumnSystem N ρ κ) (i : κ) (x' : PartitionPath N) (β' : ℝ) : FilteredColumnSystem N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩

theorem isAdmissibleInProof_6 [DecidableEq ρ] {s : FilteredColumnSystem N ρ κ} (hz : Q PartitionPath.zero) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.subInProof φ).IsAdmissible Q :=
  ⟨fun i => Sum.rec hx (fun _ => hz) i, fun j => ⟨.inr j, fun j' => by simp [subInProof, Matrix.one_apply]⟩⟩
theorem starIdentityIsAdmissible {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (starIdentity x β x' β').IsAdmissible Q :=
  ⟨fun b => by cases b <;> simp [starIdentity, hx, hx'], fun _ => ⟨false, fun _ => by simp [starIdentity]⟩⟩
private theorem isAdmissibleInProof_5 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b <;> simp [twoColumnTest, hx, hx'], fun _ => ⟨false, fun _ => by simp [twoColumnTest]⟩⟩
theorem isAdmissibleInProof [DecidableEq ρ] {x : ρ → PartitionPath N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (identitySystem x β).IsAdmissible Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [identitySystem, Matrix.one_apply]⟩⟩
theorem IsAdmissible.elimEqMatrix [DecidableEq ρ] [DecidableEq ρ'] {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (h : s.IsAdmissible Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.blockUpperTriangular u s').IsAdmissible Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' => by rcases j' with j' | j' <;> simp [FilteredColumnSystem.blockUpperTriangular, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' => by rcases j' with j' | j' <;> simp [FilteredColumnSystem.blockUpperTriangular, hi, hu0]⟩
theorem IsAdmissible.mprInProof [DecidableEq ρ] [DecidableEq ρ'] {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (h : s.IsAdmissible Q)
    (h' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q :=
  h.elimEqMatrix h'.1 fun j => let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ => rfl⟩
end FilteredColumnSystem

namespace ColumnFunctionalAxioms
variable (h : ColumnFunctionalAxioms Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem monoSelLe {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (hvImpl : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i => if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; exact Matrix.submatrix_one_equiv _
  · ext j i; simp [Matrix.mul_apply, Matrix.one_apply, hvImpl]
  · intro k i hq
    obtain rfl : c i = k := by by_contra hNeInProof; simp [hNeInProof] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem leAntisymmHsEq {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (hvImpl : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.monoSelLe hs hs' e c hvImpl hx fun i => (hβ i).le)
    (h.monoSelLe hs' hs e.symm c.symm (fun j i => by simpa using (hvImpl (e.symm j) (c.symm i)).symm)
      (fun i => by simpa using (hx (c.symm i)).symm) fun i => by simpa using (hβ (c.symm i)).ge)

theorem starIdentityEqAdd {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (FilteredColumnSystem.starIdentity x β x' β') = f (FilteredColumnSystem.twoColumnTest x x' (β' - β)) + β := by
  have e : FilteredColumnSystem.starIdentity x β x' β' = (FilteredColumnSystem.twoColumnTest x x' (β' - β)).withShifts fun i => (FilteredColumnSystem.twoColumnTest x x' (β' - β)).β i
      + β := by
    simp only [FilteredColumnSystem.starIdentity, FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.withShifts]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (FilteredColumnSystem.isAdmissibleInProof_5 hx hx' _)]
  simp

theorem starIdentityIdentity {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (FilteredColumnSystem.starIdentity x β x' β') = f (FilteredColumnSystem.starIdentity x' β' x β) :=
  h.leAntisymmHsEq (FilteredColumnSystem.starIdentityIsAdmissible hx' hx β' β) (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ => rfl) (fun b => by cases b <;> rfl)
    fun b => by cases b <;> rfl

theorem starIdentityIdentity_3 {x : PartitionPath N} (hx : Q x) (β : ℝ) : f (FilteredColumnSystem.starIdentity x β x β) = β := by
  have hd : (FilteredColumnSystem.identitySystem (fun _ : Unit => x) fun _ => β).IsAdmissible Q := FilteredColumnSystem.isAdmissibleInProof (fun _ => hx) _
  have ht := FilteredColumnSystem.starIdentityIsAdmissible hx hx β β
  have hRangeNotMem : f (FilteredColumnSystem.identitySystem (fun _ : Unit => x) fun _ => β) = β := by rw [h.diag _ _ fun _ => hx]; simp
  refine (le_antisymm ?_ ?_).trans hRangeNotMem
  · exact h.monoSelLe hd ht (Equiv.refl Unit) (fun _ => ()) (fun _ _ => by simp [FilteredColumnSystem.starIdentity, FilteredColumnSystem.identitySystem])
      (fun _ => by simp [FilteredColumnSystem.starIdentity, FilteredColumnSystem.identitySystem]) fun _ => by simp [FilteredColumnSystem.starIdentity, FilteredColumnSystem.identitySystem]
  · exact h.monoSelLe ht hd (Equiv.refl Unit) (fun _ => false) (fun _ _ => by simp [FilteredColumnSystem.starIdentity, FilteredColumnSystem.identitySystem])
      (fun _ => by simp [FilteredColumnSystem.starIdentity, FilteredColumnSystem.identitySystem]) fun _ => by simp [FilteredColumnSystem.starIdentity, FilteredColumnSystem.identitySystem]

theorem updateLeStarIdentity {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q) [DecidableEq κ] (i : κ) {x' : PartitionPath N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (FilteredColumnSystem.starIdentity (s.x i) (s.β i) x' β') := by
  have hS : (s.fromColsElim i x' β').IsAdmissible Q :=
    ⟨fun c => Sum.rec hs.1 (fun _ => hx') c, fun j =>
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [FilteredColumnSystem.fromColsElim] using hk⟩⟩
  have h1 : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f (s.fromColsElim i x' β') := by
    refine h.monoSelLe hS ⟨fun c => ?_, hs.2⟩ (Equiv.refl ρ) (fun k => if k = i then .inr () else
        .inl k)
      (fun j k => ?_) (fun k => ?_) (fun k => ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [FilteredColumnSystem.fromColsElim, hk]
  set D : FilteredColumnSystem N Unit Unit := FilteredColumnSystem.identitySystem (fun _ => s.x i) fun _ => s.β i with hD
  set T := FilteredColumnSystem.starIdentity (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c => Sum.elim (fun _ => 0) (fun _ => 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ => s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b => Sum.elim
    (fun _ => (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k => if a = .inr k then 1 else 0) fun _ => if a = .inl true then 1 else 0) b with
        hq
  have hDv : D.IsAdmissible Q := FilteredColumnSystem.isAdmissibleInProof (fun _ => hs.1 i) _
  have hTvImpl : T.IsAdmissible Q := FilteredColumnSystem.starIdentityIsAdmissible (hs.1 i) hx' _ _
  have hB : (D.blockUpperTriangular u (s.fromColsElim i x' β')).IsAdmissible Q := hDv.elimEqMatrix hS.1 fun j =>
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [FilteredColumnSystem.fromColsElim] using hk, fun _ => by simp [hu]⟩
  have hfDImpl : f D = s.β i := by rw [hD, h.diag _ _ fun _ => hs.1 i]; simp
  have h2 := h.triangular D u _ hDv hS hB
  have h3 := h.add D _ hDv hS
  have h4 := h.add T s hTvImpl hs
  have h5 : f (D.blockUpperTriangular u (s.fromColsElim i x' β')) ≤ f (T.directSum s) := by
    refine h.mono (T.directSum s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (hTvImpl.mprInProof hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.identitySystem,
          FilteredColumnSystem.starIdentity, FilteredColumnSystem.fromColsElim]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.identitySystem, FilteredColumnSystem.starIdentity, FilteredColumnSystem.fromColsElim] at hab ⊢
      all_goals subst hab; simp
  linarith

theorem starIdentityBound {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q) {x' : κ → PartitionPath N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (FilteredColumnSystem.starIdentity (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i => if i ∈ A then x' i else s.x i,
      fun i => if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (FilteredColumnSystem.starIdentity (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set sAImpl : FilteredColumnSystem N ρ κ := ⟨s.v, fun i => if i ∈ A then x' i else s.x i, fun i => if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have hvImpl : sAImpl.IsAdmissible Q := ⟨fun i => by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.updateLeStarIdentity hvImpl a (hx' a) (β' a)
    rw [show sAImpl.x a = s.x a by simp [hsA, ha], show sAImpl.β a = s.β a by simp [hsA, ha]] at key
    have hupImpl : (⟨s.v, fun i => if i ∈ insert a A then x' i else s.x i,
        fun i => if i ∈ insert a A then β' i else s.β i⟩ : FilteredColumnSystem N ρ κ) =
        ⟨sAImpl.v, Function.update sAImpl.x a (x' a), Function.update sAImpl.β a (β' a)⟩ := by
      simp only [hsA, FilteredColumnSystem.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [hupImpl, Finset.sum_insert ha]
    linarith

theorem isAdmissibleReflLe {s : FilteredColumnSystem N ρ κ} (hz : Q PartitionPath.zero) (hs : s.IsAdmissible Q) (φ : ℝ) : f s ≤ f (s.subInProof φ) :=
  h.monoSelLe (FilteredColumnSystem.isAdmissibleInProof_6 hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ => by simp [FilteredColumnSystem.subInProof])
    (fun _ => rfl) fun _ => le_rfl
end ColumnFunctionalAxioms

section Model
variable [DecidableEq N] (hQ : PlusAevalIffScaleMoveAddData Q)
include hQ

theorem PlusAevalIffScaleMoveAddData.subLeNorm (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.OnCommonChain I x x' →
      f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (FilteredColumnSystem.twoColumnTest x PartitionPath.zero ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ ∧
      f (FilteredColumnSystem.twoColumnTest PartitionPath.zero x ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd : PartitionPath.entropyProfileDist I x PartitionPath.zero = x.norm := hI.valuationBoundEqNorm
  have hd' : PartitionPath.entropyProfileDist I PartitionPath.zero x = x.norm := by
    rw [← hd]; unfold PartitionPath.entropyProfileDist; congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have := hp I x PartitionPath.zero ϑ hx hQ.zero hI.aevalIff_18
    rw [hd] at this; linarith
  · have := hp I PartitionPath.zero x ϑ hQ.zero hx hI.aevalIff_18.symm
    rw [hd'] at this; linarith

variable (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f)
include h hf
omit hQ in
theorem BGtIsAdmissibleSubData.expBound_13 (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ :=
  (hf.le _ (FilteredColumnSystem.isAdmissibleInProof_5 hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem BGtIsAdmissibleSubData.subLeNorm {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (FilteredColumnSystem.twoColumnTest x PartitionPath.zero ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ ∧
      f (FilteredColumnSystem.twoColumnTest PartitionPath.zero x ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ :=
  hQ.subLeNorm (fun I _ _ ϑ hx hx' hc => BGtIsAdmissibleSubData.expBound_13 h hf I _ _ ϑ hx hx' hc) hx ϑ

theorem BGtIsAdmissibleSubData.tendstoGtAtTop_30 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q) :
    Tendsto (fun φ => f (s.subInProof φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : FilteredColumnSystem N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have hDv : D.IsAdmissible Q :=
    ⟨fun c => Sum.rec hs.1 (fun c => hs.1 (k c)) c, fun j => ⟨.inr j, fun j' => by simp [hD, Matrix.one_apply]⟩⟩
  have hDf : f D ≤ f s := hf.bGt.monoSelLe hs hDv (Equiv.refl ρ) (Sum.elim id k)
    (fun j c => by rcases c with c | c <;> simp [hD, hk, Matrix.one_apply])
    (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> exact le_rfl
  have hLogBound_50 : ∀ φ, f (s.subInProof φ) ≤ f s + ∑ j, gaussianPositivePart (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.bGt.starIdentityBound hDv (x' := Sum.elim s.x fun _ => PartitionPath.zero)
      (fun c => Sum.rec hs.1 (fun _ => hQ.zero) c) (Sum.elim s.β fun _ => -φ)
    have h1 : ∀ j, f (FilteredColumnSystem.starIdentity (s.x (k j)) (s.β (k j)) PartitionPath.zero (-φ)) - s.β (k j) ≤
        gaussianPositivePart (s.x (k j)).norm (s.β (k j) - -φ) := fun j => by
      rw [hf.bGt.starIdentityIdentity (hs.1 _) hQ.zero, hf.bGt.starIdentityEqAdd hQ.zero (hs.1 _)]
      have := (BGtIsAdmissibleSubData.subLeNorm hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (FilteredColumnSystem.starIdentity (D.x c) (D.β c) (Sum.elim s.x (fun _ => PartitionPath.zero) c)
        (Sum.elim s.β (fun _ => -φ) c)) - D.β c) ≤ ∑ j, gaussianPositivePart (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.bGt.starIdentityIdentity_3 (hs.1 _)] using Finset.sum_le_sum fun j _ => h1 j
    exact hr.trans (by linarith)
  have hupImpl : Tendsto (fun φ => f s + ∑ j, gaussianPositivePart (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
      (tendstoAtTop_6 _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupImpl
    (fun φ => hf.bGt.isAdmissibleReflLe hQ.zero hs φ) hLogBound_50
end Model

end ArithmeticProofFramework
