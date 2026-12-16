module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial

section PairFilterLogUpdateCommData

variable {σ τ : Type}

private theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) {f : σ → τ}
    (hf : Function.Injective f) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem algOfSize {g g' : ℕ} {K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x :=
  let ⟨H, hNeInProof, hb, hz⟩ := h
  ⟨H, hNeInProof, boundedDegree hb hg, hz⟩

private theorem algOfSize_44 {g : ℕ} {K : Type} [CommRing K] {y : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} (h : AlgOfSize g (y ∘ f) x) : AlgOfSize g y x := by
  obtain ⟨H, hNeInProof, hb, hz⟩ := h
  refine ⟨rename (Option.map f) H, ?_, boundedDegreeRename hb (Option.map_injective hf), ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective _ (Option.map_injective hf))).mpr hNeInProof
  · have : (fun o : Option τ ↦ o.elim x y) ∘ Option.map f = fun o ↦ o.elim x (y ∘ f) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, this]
    exact hz

private theorem notAlgebraicIndependent_9 {g : ℕ} {K : Type} [Field K] [CharZero K]
    {z : τ → K} (h : Exceptional g z) : ¬ AlgebraicIndependent ℚ z := by
  obtain ⟨H, hNeInProof, -, hz⟩ := h
  intro hi
  apply hNeInProof
  apply map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ))
  rw [map_zero]
  apply hi
  rw [aeval_map_algebraMap, hz, map_zero]

private theorem isAlgebraicIntermediateField {g : ℕ} {K : Type} [Field K] [CharZero K] {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  exact notAlgebraicIndependent_9 h (AlgebraicIndependent.option_iff.mpr ⟨hy, hx⟩)

end PairFilterLogUpdateCommData

section BGtPrimePrimeSetoidData

variable {K : Type} [Field K] [CharZero K]

private def toFunMapOne_19 {M : IntermediateField ℚ K} {E : Type} [Field E] [Algebra E K]
    (L : IntermediateField E K) (h : ∀ a ∈ M, a ∈ L) : M →+* L where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CharZero K] in
private theorem isAlgebraicAdjoin_18 {A B : Type} [Field A] [Field B] [Algebra A K] [Algebra B K]
    (f : A →+* B) (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a) {x : K}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  let := f.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun a ↦ (hf a).symm
  exact hx.tower_top B

omit [CharZero K] in
private theorem algebraicIndependent_57 {A B : Type} [Field A] [Field B] [Algebra A K]
    [Algebra B K] (f : A →+* B) (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a)
    (halg : ∀ b : B, IsAlgebraic A (algebraMap B K b)) {ι : Type} {x : ι → K}
    (hx : AlgebraicIndependent A x) : AlgebraicIndependent B x := by
  let := f.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun a ↦ (hf a).symm
  have : Algebra.IsAlgebraic A B := ⟨fun b ↦
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A B K) (algebraMap B K).injective).mp
      (halg b)⟩
  exact hx.extendScalars B

private theorem isAlgebraicGtAlgebraMap {M : IntermediateField ℚ K} {s : Set K}
    (hs : ∀ a ∈ s, IsAlgebraic M a) {a : K} (ha : a ∈ IntermediateField.adjoin ℚ s) :
    IsAlgebraic M a := by
  have : IntermediateField.adjoin ℚ s ≤ (algebraicClosure M K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun b hb ↦ mem_algebraicClosure_iff.mpr (hs b hb)
  exact mem_algebraicClosure_iff.mp (this ha)

private theorem isTranscendenceBasisGen {α γ ι : Type} {a : α → K} {c : γ → K}
    {t : ι → K} (hind : AlgebraicIndependent ℚ (Sum.elim a t)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j))
    (hK : ∀ z : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a t))) z) :
    IsTranscendenceBasis (gen c) t := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← IntermediateField.isAlgebraic_adjoin_iff_top]
  constructor
  · have hswap : Sum.elim a t ∘ Sum.swap = Sum.elim t a := by
      funext i
      cases i <;> rfl
    have h₁ := (AlgebraicIndependent.sumElim_iff.mp
      (hswap ▸ hind.comp _ (Function.LeftInverse.injective Sum.swap_swap))).2
    refine algebraicIndependent_57
      (toFunMapOne_19 (M := IntermediateField.adjoin ℚ (Set.range a)) (gen c) fun z hz ↦ ?_)
      (fun _ ↦ rfl)
      (fun b ↦ isAlgebraicGtAlgebraMap ?_ b.2)
      (IntermediateField.algebraicIndependent_adjoin_iff.mpr h₁)
    · exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i) :
        IntermediateField.adjoin ℚ (Set.range a) ≤ gen c) hz
    · rintro _ ⟨j, rfl⟩
      exact hc j
  · refine ⟨fun z ↦ isAlgebraicAdjoin_18 (toFunMapOne_19
      (M := IntermediateField.adjoin ℚ (Set.range (Sum.elim a t)))
      (IntermediateField.adjoin (gen c) (Set.range t)) fun b hb ↦ ?_) (fun _ ↦ rfl) (hK z)⟩
    refine (IntermediateField.adjoin_le_iff.mpr ?_ :
      IntermediateField.adjoin ℚ (Set.range (Sum.elim a t)) ≤
        (IntermediateField.adjoin (gen c) (Set.range t)).restrictScalars ℚ) hb
    rintro _ ⟨i | i, rfl⟩
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact (IntermediateField.adjoin (gen c) (Set.range t)).algebraMap_mem ⟨a i, ha i⟩
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin (gen c) (Set.range t) ⟨i, rfl⟩

end BGtPrimePrimeSetoidData

section Jacobian

variable {F : Type} [Field F]

private theorem aevalIdentity_53 {α β : Type} [Fintype α] [Fintype β] (f : α → β) (w v : β → F)
    (P : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f P)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, rename_X, pderiv_mul, pderiv_X, map_add, aeval_X, aeval_rename, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval _), map_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Function.comp_apply]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hp]

private theorem mvPolynomialEqAeval_5 {γ σ : Type} (c : γ → F) (t : σ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j ↦ C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases b <;> simp

private theorem aevalIdentity_514 {γ σ : Type} (c : γ → F) (t : σ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    aeval t (pderiv l (aeval (Sum.elim (fun j ↦ C (c j)) X) P : MvPolynomial σ F)) =
      aeval (Sum.elim c t) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b hp =>
    cases b <;>
    · simp only [map_mul, map_add, aeval_X, Sum.elim_inl, Sum.elim_inr, pderiv_mul, pderiv_C,
        pderiv_X, Pi.single_apply, mul_zero, add_zero, hp, mvPolynomialEqAeval_5, Sum.inr.injEq,
        reduceCtorEq, ite_false]
      try split_ifs
      all_goals simp

end Jacobian

section Joined

variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private def mvPolynomialInProof_706 (S : MvPolynomialSmallAevalIsLeftData σ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j ↦ rename Sum.inl (S.H j))
    (Sum.elim (fun i ↦ rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i))
      fun k ↦ rename Sum.inr (ρ k))

private def disjSumInProof_2 (S : MvPolynomialSmallAevalIsLeftData σ) : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

private def cardLead (S : MvPolynomialSmallAevalIsLeftData σ) : S.U ⊕ S.T ≃ disjSumInProof_2 (ν := ν) S where
  toFun := Sum.elim (fun j ↦ ⟨.inl j, by simp [disjSumInProof_2]⟩)
    fun i ↦ ⟨.inr (.inl i), by simp [disjSumInProof_2]⟩
  invFun
    | ⟨.inl j, h⟩ => .inl ⟨j, by simpa [disjSumInProof_2] using h⟩
    | ⟨.inr (.inl i), h⟩ => .inr ⟨i, by simpa [disjSumInProof_2] using h⟩
    | ⟨.inr (.inr _), h⟩ => absurd h (by simp [disjSumInProof_2])
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _ | _, h⟩ <;> first | rfl | simp [disjSumInProof_2] at h

private theorem disjSumMvPolynomial {F : Type} [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ}
    {S : MvPolynomialSmallAevalIsLeftData σ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {c : S.γ → F} (hx : TangentImpl ρ x v)
    (hS : S.RelativeInequalityAt c (x ∘ .inl)) : AevalPderivCondition (disjSumInProof_2 S) (mvPolynomialInProof_706 S ρ) (Sum.elim c x) := by
  obtain ⟨⟨hH, hJoined_3⟩, hR, hDerivation_16⟩ := hS
  have hf : Sum.elim c x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) = Sum.elim c (x ∘ .inl) := by
    funext b
    cases b <;> rfl
  refine ⟨?_, fun u hu hkerImpl ↦ ?_⟩
  · rintro (j | i | k) hi
    · rw [mvPolynomialInProof_706, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact hH j (by simpa [disjSumInProof_2] using hi)
    · rw [mvPolynomialInProof_706, Sum.elim_inr, Sum.elim_inl, aeval_rename, hf, ← mvPolynomialEqAeval_5]
      exact hR i (by simpa [disjSumInProof_2] using hi)
    · rw [mvPolynomialInProof_706, Sum.elim_inr, Sum.elim_inr, aeval_rename, Sum.elim_comp_inr]
      exact hx.1 k
  have hc : u ∘ Sum.inl = 0 := by
    refine hJoined_3 _ (fun l hl ↦ hu _ (by simpa [disjSumInProof_2] using hl)) fun j hj ↦ ?_
    have := hkerImpl (.inl j) (by simpa [disjSumInProof_2] using hj)
    rwa [mvPolynomialInProof_706, Sum.elim_inl, aevalIdentity_53, Sum.elim_comp_inl] at this
  have hs : u ∘ Sum.inr ∘ Sum.inl = 0 := by
    refine hDerivation_16 _ (fun l hl ↦ hu _ (by simpa [disjSumInProof_2] using hl)) fun i hi ↦ ?_
    have := hkerImpl (.inr (.inl i)) (by simpa [disjSumInProof_2] using hi)
    rw [mvPolynomialInProof_706, Sum.elim_inr, Sum.elim_inl, aevalIdentity_53, hf,
      Fintype.sum_sum_type] at this
    have hc' : ∀ a, u (.inl a) = 0 := fun a ↦ congrFun hc a
    simpa [aevalIdentity_514, hc'] using this
  have hn : u ∘ Sum.inr ∘ Sum.inr = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (funext fun k ↦ ?_)
    have := hkerImpl (.inr (.inr k)) (by simp [disjSumInProof_2])
    rw [mvPolynomialInProof_706, Sum.elim_inr, Sum.elim_inr, aevalIdentity_53, Sum.elim_comp_inr,
      Fintype.sum_sum_type] at this
    have hs' : ∀ i, u (.inr (.inl i)) = 0 := fun i ↦ congrFun hs i
    simpa [Matrix.mulVec, dotProduct, hs', mul_comm] using this
  funext l
  rcases l with j | i | k
  exacts [congrFun hc j, congrFun hs i, congrFun hn k]

end Joined

private theorem addBound_60 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ 5 * g ≤ G' g := by
  obtain ⟨⟨hmono, hpowImpl⟩, hitImpl⟩ := h
  have hsq : ∀ b, 5 * b + 1 ≤ G b := fun b ↦ by
    have h₁ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₂ : 5 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    exact h₂.trans (h₁.trans (hpowImpl b))
  have hiterImpl : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (by linarith [hsq b] : b ≤ G b).trans (ih (G b))
  have h₁ : G (G g) ≤ G' g := (hiterImpl 97 (G (G g))).trans (hitImpl g)
  have h₂ : G g ≤ G (G g) := hmono (by linarith [hsq g])
  exact ⟨(hmono (by linarith [hsq g])).trans h₁, by linarith [hsq g]⟩

theorem hGGHcard : DualConditionLiftCondition_5 := by
  intro finrankInProof_22 liftInProof_39 leMaxRight G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ hS hx isIntegralInProof_181
  have hEt : SizeCalculus.CharZeroMvPolynomialCondition_2 G := hL.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hbdImpl, hPowEqLeTrans_39⟩ := addBound_60 hGG' g
  have h₀ := disjSumMvPolynomial hx isIntegralInProof_181
  obtain ⟨K, _, _, w, htop, hspImpl, hzeroImpl, hind⟩ := liftInProof_39 _ F _ _ _ h₀
  have hw := leMaxRight _ K F _ _ w _ hspImpl hzeroImpl h₀
  have hMem_43 : Specialises (w ∘ Sum.inl) c := fun f hf ↦ by
    have := hspImpl (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have hwc : AevalPderivCondition S.U S.H (w ∘ Sum.inl) := leMaxRight _ K F _ _ _ _ hMem_43 (fun j hj ↦ by
    have := hzeroImpl (.inl j) (by simpa [disjSumInProof_2] using hj)
    rwa [mvPolynomialInProof_706, Sum.elim_inl, aeval_rename] at this) isIntegralInProof_181.1
  set y := S.vEqAlgebraicIndependent (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)
  have hfy : (fun t : disjSumInProof_2 (ν := ν) S ↦ w t) ∘ cardLead S = y := by
    funext i
    cases i <;> rfl
  have hy : AlgebraicIndependent ℚ y := hfy ▸ hind.comp _ (cardLead (ν := ν) S).injective
  have hsize : ∀ l, AlgOfSize (G' g) y (w l) := fun l ↦ by
    have hCardEqHbound : Fintype.card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
      rw [Fintype.card_sum]
      have := hS.1
      omega
    have hb : ∀ i ∉ disjSumInProof_2 (ν := ν) S, Bounded (2 * g) (mvPolynomialInProof_706 S ρ i) := by
      rintro (j | i | k) -
      · exact boundedDegree (boundedDegreeRename (hS.2.1 j) Sum.inl_injective) (by omega)
      · exact boundedDegree (boundedDegreeRename (hS.2.2 i) (Sum.inl_injective.sumElim
          (Sum.inr_injective.comp Sum.inl_injective) fun _ _ ↦ Sum.inl_ne_inr)) (by omega)
      · exact boundedDegree (boundedDegreeRename (hρ k) Sum.inr_injective) (by omega)
    have h := hEt (2 * g) _ K _ _ w hCardEqHbound hb hw l
    have hsymm : y ∘ (cardLead (ν := ν) S).symm = fun t : disjSumInProof_2 (ν := ν) S ↦ w t := by
      rw [← hfy, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rw [← hsymm] at h
    exact algOfSize (algOfSize_44 (cardLead (ν := ν) S).symm.injective h) hbdImpl
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl))
      fun i : S.T ↦ ((w ∘ Sum.inr) ∘ Sum.inl) i := by
    refine isTranscendenceBasisGen (a := fun j : S.U ↦ (w ∘ Sum.inl) j) hy
      (fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) (fun j ↦ ?_) fun z ↦ ?_
    · have hyU : AlgebraicIndependent ℚ (y ∘ Sum.inl) := hy.comp Sum.inl Sum.inl_injective
      exact isAlgebraicIntermediateField hyU (hEt g S.γ K S.U S.H _ hS.1 (fun j _ ↦ hS.2.1 j) hwc j)
    · refine isAlgebraicGtAlgebraMap (s := Set.range w) ?_
        (show z ∈ gen w from htop ▸ IntermediateField.mem_top)
      rintro _ ⟨l, rfl⟩
      exact isAlgebraicIntermediateField hy (hsize l)
  replace hbasis := (isTranscendenceBasis_equiv S.T.equivFin.symm).mpr hbasis
  obtain ⟨D, isLeftInProof_7, hSpanGtWithLp⟩ := finrankInProof_22 K _ _ _ hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, eq_top_iff.mpr fun z _ ↦ ?_⟩
    have hz : z ∈ gen w := htop ▸ IntermediateField.mem_top
    rw [Set.Finite.coe_toFinset]
    refine (IntermediateField.adjoin_le_iff.mpr fun b hb ↦ ?_ :
      gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ) hz
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ hb
  let X : FieldCharZeroCharZeroContractionData :=
    { K := K
      κ := gen (w ∘ Sum.inl)
      contractionInProof := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
      fg := hfg
      s := S.T.card
      T := _
      basis := hbasis
      D := D
      vertical := isLeftInProof_7
      dual := hSpanGtWithLp }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, S.T.equivFin.symm, fun _ ↦ rfl,
    ⟨hy, rfl, ?_, ?_, fun j ↦ hsize _, fun l ↦ hsize _, fun i ↦ hsize _⟩, ?_, fun i ↦ ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact htop
  · have h₁ := S.U.card_le_univ
    have h₂ := S.T.card_le_univ
    have h₃ := hS.1
    rw [Fintype.card_sum] at hcard
    change Fintype.card (S.U ⊕ S.T) + Fintype.card S.γ + Fintype.card (σ ⊕ ν) + S.T.card ≤ G' g
    simp only [Fintype.card_sum, Fintype.card_coe]
    omega
  · rw [Sum.elim_comp_inl_inr]
    exact hspImpl
  · have := hzeroImpl (.inr (.inr i)) (by simp [disjSumInProof_2])
    rwa [mvPolynomialInProof_706, Sum.elim_inr, Sum.elim_inr, aeval_rename] at this

end Arithmetic.V.EffectiveForm.Field
