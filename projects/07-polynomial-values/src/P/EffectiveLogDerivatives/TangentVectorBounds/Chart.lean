module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open Fintype (card)

namespace DualConditionEtaleCoordinates

theorem boundedDegreeRename {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem exceptionalInProof_4 {σ σ' R : Type} [CommRing R] {e : ℕ} {t : σ → R} {f : σ' → σ}
    (hf : Function.Injective f) (h : Exceptional e (t ∘ f)) : Exceptional e t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f hf (h'.trans (map_zero _).symm)), boundedDegreeRename hf hb, ?_⟩
  rw [aeval_rename]
  exact h0

theorem renameRenameInjective {σ σ' F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} {t : σ → F} (f : σ' ≃ σ)
    (h : MvPolynomialAevalCondition_2 e r (t ∘ f)) : MvPolynomialAevalCondition_2 e r t := by
  obtain ⟨H, hH, hd, hc, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f f.injective (h'.trans (map_zero _).symm)),
    (totalDegree_rename_le _ _).trans hd, fun α => ?_, ?_⟩
  · have hα : α = Finsupp.mapDomain f (Finsupp.mapDomain f.symm α) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [hα, coeff_rename_mapDomain f f.injective]
    exact hc _
  · rw [eval_rename]
    exact h0

theorem lEqTop {K K' ι σ : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K K']
    {v : ι → K} (hvImpl : gen v = ⊤) {x : σ → K'} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (L : IntermediateField ℚ K') (algebraMapInProof_161 : ∀ i, algebraMap K K' (v i) ∈ L) (hxL : ∀ i, x i ∈ L) : L = ⊤ := by
  have hK : ∀ f : K, algebraMap K K' f ∈ L := by
    intro f
    have hle : gen v ≤ L.comap (algebraMap K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact algebraMapInProof_161 i
    exact hle (hvImpl ▸ IntermediateField.mem_top)
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := hx ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin K (Set.range x)).toSubfield ≤ L.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact hK f
    · exact hxL i
  exact hle hy

variable (X : EtaleCoordinates) {τ : Type} [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [CharZero K']
  [Algebra X.K K'] (x' : S.γ ⊕ τ → K')

def argInProof_7 : X.ι ⊕ τ → K' := Sum.elim (algebraMap X.K K' ∘ X.w) (x' ∘ Sum.inr)

def intermediateFieldAdjoin_5 (htop : gen (Sum.elim (elimAlgebraMap_4 X S x') (argInProof_7 X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (elimAlgebraMap_4 X S x')) (elimAlgebraMap_2 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (hvImpl : ∀ i, ∀ x ∈ gen (elimAlgebraMap_4 X S x'), D i x = 0)
    (hd : ∀ i j, D i ((elimAlgebraMap_2 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) : FieldCharZeroCharZeroContractionData where
  K := K'
  κ := gen (elimAlgebraMap_4 X S x')
  contractionInProof := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  fg := by
    refine ⟨(Set.finite_range (Sum.elim (elimAlgebraMap_4 X S x') (argInProof_7 X S x'))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro y _
    have hle : gen (Sum.elim (elimAlgebraMap_4 X S x') (argInProof_7 X S x')) ≤
        (IntermediateField.adjoin (gen (elimAlgebraMap_4 X S x')) (Set.range (Sum.elim (elimAlgebraMap_4 X S x') (argInProof_7 X S x')))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    exact hle (htop ▸ IntermediateField.mem_top)
  s := S.T.card
  T := elimAlgebraMap_2 X S x' ∘ S.T.equivFin.symm
  basis := hb
  D := D
  vertical := hvImpl
  dual := hd

def chartImpl (htop : gen (Sum.elim (elimAlgebraMap_4 X S x') (argInProof_7 X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (elimAlgebraMap_4 X S x')) (elimAlgebraMap_2 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (hvImpl : ∀ i, ∀ x ∈ gen (elimAlgebraMap_4 X S x'), D i x = 0)
    (hd : ∀ i j, D i ((elimAlgebraMap_2 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) (z' : PointImpl K' ℚ)
    (hloc : SubmonoidEtaleCoordinatesIsOpenData z')
    (hmem : (∀ k, elimAlgebraMap_4 X S x' k ∈ z'.A) ∧ (∀ l, argInProof_7 X S x' l ∈ z'.A) ∧
      ∀ i, (elimAlgebraMap_2 X S x' ∘ S.T.equivFin.symm) i ∈ z'.A) : EtaleCoordinates where
  toFieldCharZeroCharZeroContractionData := intermediateFieldAdjoin_5 X S x' htop hb D hvImpl hd
  γ := X.γ ⊕ S.γ
  ι := X.ι ⊕ τ
  c := (elimAlgebraMap_4 X S x' : X.γ ⊕ S.γ → K')
  w := (argInProof_7 X S x' : X.ι ⊕ τ → K')
  m := S.U.card
  j := fun k => Sum.inr (S.U.equivFin.symm k : S.γ)
  z := z'
  isLocal := hloc
  mem := hmem

omit [CharZero K'] in
theorem inlEqAlgebraMap_2 (a : Fin X.m ↪ S.γ)
    (heq : ∀ i ∉ mvPolynomialElimInr X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvPolynomialInProof_183 X S a i) = 0)
    (k : Fin X.m) : x' (.inl (a k)) = algebraMap X.K K' (X.c (X.j k)) := by
  classical
  have hnot : (Sum.inl (a k) : S.γ ⊕ τ) ∉ mvPolynomialElimInr X S a := by
    simp only [mvPolynomialElimInr, Finset.inl_mem_disjSum, Finset.mem_filter, not_and, not_forall, not_not]
    exact fun _ => ⟨k, rfl⟩
  have hch : ∀ h : ∃ k', a k' = a k, h.choose = k := fun h => a.injective h.choose_spec
  have hex : ∃ k', a k' = a k := ⟨k, rfl⟩
  have h := heq _ hnot
  simp only [mvPolynomialInProof_183, Sum.elim_inl, hex, ↓reduceDIte, hch, map_sub, aeval_X,
    Sum.elim_inr, Function.comp_apply, EtaleCoordinates.y, sub_eq_zero] at h
  exact h

end DualConditionEtaleCoordinates

open DualConditionEtaleCoordinates in
theorem dualIndep_3 : DualConditionEtaleCoordinates := by
  intro dual indep deriv etaleInProof_16 X g e τ _ ω S c a K' _ _ _ x' z' hX hτ hS he hT ha hloc hvalImpl hx' heq hind htop
    hallImpl hb
  classical
  set eT := S.T.equivFin
  set toFunFinsupp := S.U.equivFin
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have hb' : IsTranscendenceBasis (gen (elimAlgebraMap_4 X S x')) (elimAlgebraMap_2 X S x' ∘ eT.symm) := hb.comp_equiv eT.symm
  obtain ⟨D, hDv, hDd⟩ := dual K' (gen (elimAlgebraMap_4 X S x')) S.T.card _ hb'
  have htop' : gen (Sum.elim (elimAlgebraMap_4 X S x') (argInProof_7 X S x')) = ⊤ := by
    refine lEqTop hX.top htop _ ?_ ?_
    · rintro (k | l)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inl k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl l), rfl⟩
    · rintro (j | t)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inr j), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inr t), rfl⟩
  have hEquivFin : ∀ p : S.T, elimAlgebraMap_2 X S x' p ∈ z'.A ∧ z'.val (elimAlgebraMap_2 X S x' p) = t₀ p := by
    rintro ⟨i | t, hi⟩
    · exact hvalImpl _ (X.mem.2.2 i)
    · exact hx' (.inr t)
  have hmem : (∀ k, elimAlgebraMap_4 X S x' k ∈ z'.A) ∧ (∀ l, argInProof_7 X S x' l ∈ z'.A) ∧
      ∀ i, (elimAlgebraMap_2 X S x' ∘ eT.symm) i ∈ z'.A := by
    refine ⟨?_, ?_, fun i => (hEquivFin _).1⟩
    · rintro (k | j)
      · exact (hvalImpl _ (X.mem.1 k)).1
      · exact (hx' (.inl j)).1
    · rintro (l | t)
      · exact (hvalImpl _ (X.mem.2.1 l)).1
      · exact (hx' (.inr t)).1
  set X' := chartImpl X S x' htop' hb' D hDv hDd z' hloc hmem
  have hfix := inlEqAlgebraMap_2 X S x' a heq
  let mvPolynomialInProof_12 : Fin X.m ⊕ Fin X.s → Fin X'.m ⊕ Fin X'.s :=
    Sum.map (fun k => toFunFinsupp ⟨a k, (ha k).1⟩) fun i => eT ⟨.inl i, hT i⟩
  have hIdealIdentity_6 : Function.Injective mvPolynomialInProof_12 := by
    exact Sum.map_injective.2 ⟨fun k k' h => a.injective (congrArg Subtype.val (toFunFinsupp.injective h)),
      fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
  have hYEqSingle : ∀ t, X'.y (mvPolynomialInProof_12 t) = algebraMap X.K K' (X.y t) := by
    rintro (k | i)
    · show x' (.inl (toFunFinsupp.symm (toFunFinsupp ⟨a k, (ha k).1⟩) : S.γ)) = _
      rw [Equiv.symm_apply_apply]
      exact hfix k
    · show elimAlgebraMap_2 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
  have hsize : ∀ g₀ x, AlgOfSize g₀ X.y x → AlgOfSize g₀ X'.y (algebraMap X.K K' x) :=
    fun g₀ x h => etaleInProof_16 g₀ g₀ _ _ X.K K' (algebraMap X.K K') mvPolynomialInProof_12 X.y X'.y x hIdealIdentity_6 hYEqSingle le_rfl h
  have hconst : ∀ x ∈ X.κ, algebraMap X.K K' x ∈ gen (elimAlgebraMap_4 X S x') := by
    intro x hx
    rw [hX.base] at hx
    have hle : gen X.c ≤ (gen (elimAlgebraMap_4 X S x')).comap (algebraMap X.K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨.inl k, rfl⟩
    exact hle hx
  let ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X' :=
    { j := algebraMap X.K K'
      e := ⟨fun i => eT ⟨.inl i, hT i⟩, fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
      coord := fun i => by
        show elimAlgebraMap_2 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      const := hconst
      size := hsize
      val := hvalImpl }
  refine ⟨X', ε, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.inr, fun t => (hx' (.inr t)).2, fun u hu hj hw => deriv X.K K' (S.γ ⊕ τ) x' htop u hj ?_⟩
    rintro (j | t)
    · exact hu (x' (.inl j)) (IntermediateField.subset_adjoin ℚ (Set.range (elimAlgebraMap_4 X S x')) ⟨.inr j, rfl⟩)
    · exact hw t
  · have hy : X'.y = elimInl_4 X S x' ∘ Sum.map toFunFinsupp.symm eT.symm := by
      funext t
      rcases t with k | i <;> rfl
    have elimPos : ∀ x, AlgOfSize g X.y x → AlgOfSize e X'.y (algebraMap X.K K' x) := fun x h =>
      etaleInProof_16 g e _ _ K' K' (RingHom.id K') id X'.y X'.y _ Function.injective_id (fun _ => rfl) (by omega)
        (hsize g x h)
    have hnew : ∀ l, AlgOfSize e X'.y (x' l) := fun l =>
      etaleInProof_16 e e _ _ K' K' (RingHom.id K') (Sum.map toFunFinsupp eT) (elimInl_4 X S x') X'.y (x' l)
        (Sum.map_injective.2 ⟨toFunFinsupp.injective, eT.injective⟩) (by rintro (j | p) <;> simp [hy]) le_rfl (hallImpl l)
    refine ⟨?_, rfl, htop', ?_, ?_, ?_, ?_⟩
    · rw [hy]
      exact (indep X g τ S a K' x' hX hT (fun k => (ha k).1) heq hind).comp _
        (Sum.map_injective.2 ⟨toFunFinsupp.symm.injective, eT.symm.injective⟩)
    · have h1 := hX.card_le
      have h2 := hS.1
      have h3 : S.U.card ≤ card S.γ := Finset.card_le_univ _
      have h4 : S.T.card ≤ X.s + card τ := by simpa using Finset.card_le_univ S.T
      simp only [Fintype.card_sum, Fintype.card_fin] at h1
      show card (Fin S.U.card ⊕ Fin S.T.card) + card (X.γ ⊕ S.γ) + card (X.ι ⊕ τ) + S.T.card ≤ e
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (k | j)
      · exact elimPos _ (hX.size.1 k)
      · exact hnew (.inl j)
    · rintro (l | t)
      · exact elimPos _ (hX.size.2.1 l)
      · exact hnew (.inr t)
    · intro i
      refine (?_ : ∀ p : S.T, @AlgOfSize e _ K' _ X'.y (elimAlgebraMap_2 X S x' p)) (eT.symm i)
      rintro ⟨i₀ | t, hp⟩
      · exact elimPos _ (hX.size.2.2 i₀)
      · exact hnew (.inr t)
  · rintro (k | j)
    · exact .inl ⟨k, (hvalImpl _ (X.mem.1 k)).2⟩
    · exact .inr ⟨j, (hx' (.inl j)).2⟩
  · intro h J hNormLeT hω
    refine ⟨?_, fun i => ?_⟩
    · rintro (l | t)
      · show ht (z'.val (algebraMap X.K K' (X.w l))) ≤ _
        rw [(hvalImpl _ (X.mem.2.1 l)).2]
        exact hNormLeT.1 l
      · show ht (z'.val (x' (.inr t))) ≤ _
        rw [(hx' (.inr t)).2]
        exact hω t
    · show ht (z'.val (elimAlgebraMap_2 X S x' (eT.symm i))) ≤ _
      rw [(hEquivFin _).2]
      generalize eT.symm i = p
      rcases p with ⟨i₀ | t, hp⟩
      · exact hNormLeT.2 i₀
      · exact hω t
  · intro e' r hswapInProof
    have hy : z'.val ∘ X'.y = S.vEqAlgebraicIndependent c t₀ ∘ Sum.map toFunFinsupp.symm eT.symm := by
      funext t
      rcases t with k | i
      · exact (hx' (.inl _)).2
      · exact (hEquivFin _).2
    have hT' : z'.val ∘ X'.T = (fun p : S.T => t₀ p) ∘ eT.symm := funext fun i => (hEquivFin _).2
    rcases hswapInProof with h | h
    · exact .inl (exceptionalInProof_4 (Sum.map_injective.2 ⟨toFunFinsupp.symm.injective, eT.symm.injective⟩)
        (by rw [← hy]; exact h))
    · exact .inr (renameRenameInjective eT.symm (by rw [← hT']; exact h))

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
