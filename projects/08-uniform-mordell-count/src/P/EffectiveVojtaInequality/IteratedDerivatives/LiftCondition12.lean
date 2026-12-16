module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs existsSubalgebraAlgebraicIndependent ArithmeticCondition_75)

section Word
variable {K : Type} [Field K] [CharZero K]

private theorem succIdentity_3 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    matrixNeNatAbs u x = u 0 (matrixNeNatAbs (fun j => u j.succ) x) := by
  simp [matrixNeNatAbs, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

private theorem mulIdentity_1570 {m : ℕ} (u : Fin m → Derivation ℚ K K) {c : K} (hc : ∀ j, u j c = 0)
    (x : K) :
    matrixNeNatAbs u (c * x) = c * matrixNeNatAbs u x := by
  induction m with
  | zero => simp [matrixNeNatAbs]
  | succ m ih =>
    rw [succIdentity_3, succIdentity_3, ih (fun j => u j.succ) (fun j => hc _), Derivation.leibniz, hc 0]
    simp

private theorem sumEqZero_52 {r m : ℕ} (v : Fin r → Derivation ℚ K K) (a : Fin m → Fin r)
    {τ : Type} [Fintype τ] (c x : τ → K) (hc : ∀ l b, v b (c l) = 0) (h : ∑ l, c l * x l = 0) :
    ∑ l, c l * matrixNeNatAbs (v ∘ a) (x l) = 0 := by
  have h' := congrArg (matrixNeNatAbs (v ∘ a)) h
  rw [map_sum, map_zero] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => (mulIdentity_1570 (v ∘ a) (fun j => hc l (a j)) (x l)).symm

omit [CharZero K] in
private theorem cEqZero_25 {R : Type} [CommRing R] [Algebra R K] {n k : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent R t) (c : (Fin n → Fin k) → R)
    (h : ∑ l, algebraMap R K (c l) * existsSubalgebraAlgebraicIndependent t l = 0) : c = 0 := by
  classical
  let f : (Fin n → Fin k) → (Fin n →₀ ℕ) := fun l =>
    Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
  have hf : Function.Injective f := by
    intro l l' e
    funext j
    exact Fin.ext (by simpa [f] using DFunLike.congr_fun e j)
  let P : MvPolynomial (Fin n) R := ∑ l, MvPolynomial.monomial (f l) (c l)
  have hP : MvPolynomial.aeval t P = 0 := by
    rw [← h]
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, existsSubalgebraAlgebraicIndependent]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.1 ht (hP.trans (map_zero _).symm)
  funext l
  have e := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (f l)) hP0
  simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hf.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using e

end Word

private theorem ofFiniteEmbedding {α : Type} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : n ≤ S.ncard) :
    Nonempty (Fin n ↪ S) := by
  have : Finite S := hS
  have := Fintype.ofFinite S
  refine Function.Embedding.nonempty_of_card_le ?_
  rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]


private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : AlgOfSize a y x) (hab : a ≤ b) : AlgOfSize b y x := by
  obtain ⟨H, hH0, ⟨hdegImpl, hsum⟩, logHeightLeFinrank⟩ := h
  exact ⟨H, hH0, ⟨hdegImpl.trans hab, hsum.trans (Nat.pow_le_pow_right two_pos hab)⟩, logHeightLeFinrank⟩

private theorem sizeBound_2 {X : EtaleCoordinates} {a b : ℕ} (h : X.CardNatAbsCondition a) (hab : a ≤ b) : X.CardNatAbsCondition b := by
  have h' : SizedImpl a X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := h
  exact ⟨h'.indep, h'.base, h'.top, h'.card_le.trans hab, fun j => algOfSize (h'.size.1 j) hab,
    fun l => algOfSize (h'.size.2.1 l) hab, fun i => algOfSize (h'.size.2.2 i) hab⟩

private theorem rBound_28 (expansion : CharZeroIntermediateFieldCondition_6) (X : EtaleCoordinates) {g r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hvImpl : X.LinearIndependentCondition g v) : r ≤ X.s := by
  classical
  have hspanImpl : Set.range v ≤ Submodule.span X.K
      ((Finset.univ.image X.D : Finset (Derivation ℚ X.K X.K)) : Set (Derivation ℚ X.K X.K)) := by
    rintro _ ⟨a, rfl⟩
    rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ (v a) (hvImpl.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span' v hvImpl.2.1 _ hspanImpl
  rw [Cardinal.mk_fin] at h
  have h' : (Finset.univ.image X.D).card ≤ X.s := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin X.s))) (f := X.D)
  have h2 : (r : Cardinal) ≤ (X.s : Cardinal) :=
    h.trans (Nat.cast_le.2 (le_trans (Fintype.card_coe _).le h'))
  exact_mod_cast h2

private theorem algebraicIndependentMemRange (X : EtaleCoordinates) {r k : ℕ} (hrs : r ≤ X.s) {σ : Type} [Finite σ]
    (Z : σ → X.K) (hrel : ∀ i : Fin (r + 1) → Fin X.s, ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧
      (∀ l, c l ∈ Set.range Z) ∧ ∑ l, c l * existsSubalgebraAlgebraicIndependent (X.T ∘ i) l = 0) :
    ∃ t : Fin (X.s - r) → X.K, AlgebraicIndependent X.κ t ∧ ∀ j, t j ∈ Set.range Z := by
  classical
  obtain ⟨u, hu⟩ := (AlgebraicIndependent.matroid X.κ X.K).exists_isBasis (Set.range Z)
  obtain ⟨hui, hCocompact, hAlgebraicIndependentMatroidIsBasis_3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hu
  have hCardinalIdentity_3 : u.Finite := (Set.finite_range Z).subset hCocompact
  by_cases hcard : X.s - r ≤ u.ncard
  · obtain ⟨e⟩ := ofFiniteEmbedding hCardinalIdentity_3 hcard
    exact ⟨fun j => (e j : X.K), hui.comp e e.injective, fun j => hCocompact (e j).2⟩
  exfalso
  push Not at hcard
  have halg : Algebra.IsAlgebraic (Algebra.adjoin X.κ (u ∪ Set.range X.T)) X.K := by
    have hT := X.basis.isAlgebraic
    exact ⟨fun a => (hT.isAlgebraic a).adjoin_of_forall_isAlgebraic
      (fun x hx => absurd (Set.subset_union_right hx.1) hx.2)⟩
  obtain ⟨B, huB, hIicFilter, hB⟩ :=
    exists_isTranscendenceBasis_between u (u ∪ Set.range X.T) Set.subset_union_left hui
  have hBcard : Cardinal.mk B = X.s := by
    rw [hB.cardinalMk_eq_trdeg, ← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hCardinalIdentity : B.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (hBcard ▸ Cardinal.natCast_lt_aleph0)
  have hNatDegreeLeN_3 : B.ncard = X.s := by
    rw [← Nat.card_coe_set_eq, Nat.card, hBcard, Cardinal.toNat_natCast]
  have hdiff : r + 1 ≤ (B \ u).ncard := by
    rw [Set.ncard_sdiff huB hCardinalIdentity_3, hNatDegreeLeN_3]
    omega
  obtain ⟨e⟩ := ofFiniteEmbedding (S := B \ u) hCardinalIdentity.sdiff hdiff
  have hT : ∀ j, ∃ i, X.T i = (e j : X.K) := fun j => by
    obtain ⟨h1, h2⟩ := (e j).2
    rcases hIicFilter h1 with h | ⟨i, hi⟩
    · exact absurd h h2
    · exact ⟨i, hi⟩
  choose i hi using hT
  let F : Fin (r + 1) ⊕ u → B := Sum.elim (fun j => ⟨e j, (e j).2.1⟩) (Set.inclusion huB)
  have hF : Function.Injective F := by
    rintro (j | x) (j' | x') h <;> have h' := congrArg Subtype.val h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, Set.coe_inclusion] at h'
    · exact congrArg Sum.inl (e.injective (Subtype.ext h'))
    · exact absurd (show (e j : X.K) ∈ u from h' ▸ x'.2) (e j).2.2
    · exact absurd (show (e j' : X.K) ∈ u from h'.symm ▸ x.2) (e j').2.2
    · exact congrArg Sum.inr (Subtype.ext h')
  have hind : AlgebraicIndependent X.κ (Sum.elim (X.T ∘ i) (fun x : u => (x : X.K))) := by
    have h := hB.1.comp F hF
    convert h using 1
    funext p
    rcases p with j | x
    · simp [F, hi]
    · simp [F]
  have ht := (AlgebraicIndependent.sumElim_iff.1 hind).2
  generalize hR : Set.range (fun x : u => (x : X.K)) = R at ht
  have aevalInProof_82 : R = u := hR ▸ Subtype.range_coe
  subst aevalInProof_82
  have ht' := ht.subalgebraAlgebraicClosure
  obtain ⟨c, hc0, submoduleMatrix_215, logInProof_168⟩ := hrel i
  have hmem : ∀ l, c l ∈ Subalgebra.algebraicClosure (Algebra.adjoin X.κ R) X.K :=
    fun l => hAlgebraicIndependentMatroidIsBasis_3 _ (submoduleMatrix_215 l)
  apply hc0
  have h0 := cEqZero_25 ht' (fun l => ⟨c l, hmem l⟩) logInProof_168
  funext l
  exact congrArg Subtype.val (congrFun h0 l)


private theorem algOfSizeHxdef {G : ℕ → ℕ} (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (findInProof_7 : EtaleCoordinatesDerivationCondition_5 G)
    (short : CharZeroDerivationCondition_24) (X : EtaleCoordinates) {r g k : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hX : X.CardNatAbsCondition g) (hvImpl : X.LinearIndependentCondition g v) (hk : k ≤ g) (hrs : r ≤ X.s) (i : Fin (r + 1) → Fin X.s)
    (hi : ¬ ArithmeticCondition_75 v (existsSubalgebraAlgebraicIndependent (k := k) (X.T ∘ i))) :
    ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧
      ∑ l, c l * existsSubalgebraAlgebraicIndependent (X.T ∘ i) l = 0 ∧ ∀ l, AlgOfSize (G^[7] g) X.y (c l) := by
  classical
  set x : (Fin (r + 1) → Fin k) → X.K := existsSubalgebraAlgebraicIndependent (k := k) (X.T ∘ i) with hxdef
  let P : ((Fin (r + 1) → Fin k) → X.K) → Prop := fun c =>
    c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧ ∑ l, c l * x l = 0
  have hex : ∃ n, ∃ c, P c ∧ (Finset.univ.filter fun l => c l ≠ 0).card = n := by
    unfold ArithmeticCondition_75 at hi
    push Not at hi
    obtain ⟨c, hcc, hcs, hc0⟩ := hi
    exact ⟨_, c, ⟨hc0, hcc, hcs⟩, rfl⟩
  obtain ⟨c, ⟨hc0, hcc, hcs⟩, hcard⟩ := Nat.find_spec hex
  have hminImpl : ∀ c', P c' → Nat.find hex ≤ (Finset.univ.filter fun l => c' l ≠ 0).card :=
    fun c' hc' => Nat.find_min' hex ⟨c', hc', rfl⟩
  obtain ⟨l₀, hNeIff_5⟩ := Function.ne_iff.1 hc0
  have hl₀ : c l₀ ≠ 0 := hNeIff_5
  set d : (Fin (r + 1) → Fin k) → X.K := fun l => c l * (c l₀)⁻¹ with hd
  have hdc : ∀ l b, v b (d l) = 0 := fun l b => by
    simp [hd, Derivation.leibniz, Derivation.leibniz_inv, hcc]
  have hd0Impl : d l₀ = 1 := mul_inv_cancel₀ hl₀
  have hds : ∑ l, d l * x l = 0 := by
    have e : ∑ l, d l * x l = (∑ l, c l * x l) * (c l₀)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by simp only [hd]; ring
    rw [e, hcs, zero_mul]
  have hFderivDistinct : ∀ l, d l ≠ 0 ↔ c l ≠ 0 := fun l => by simp [hd, hl₀]
  let p : (Fin (r + 1) → Fin k) → Prop := fun l => d l ≠ 0 ∧ l ≠ l₀
  let x' : {l // p l} → X.K := fun l => x l
  have hind : ArithmeticCondition_75 v x' := by
    intro e qIdentity uniformPoints
    by_contra hNeInProof
    let e' : (Fin (r + 1) → Fin k) → X.K := fun l => if h : p l then e ⟨l, h⟩ else 0
    have hsum : ∑ l, e' l * x l = ∑ l : {l // p l}, e l * x' l := by
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun l => e' l * x l)]
      have h2 : ∑ l : {l // ¬ p l}, e' l * x l = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [e', l.2]
      rw [h2, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [e', l.2, x']
    have hP : P e' := by
      refine ⟨?_, fun l b => ?_, hsum.trans uniformPoints⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hNeInProof
        intro h0
        apply hl
        have := congrFun h0 l.1
        simpa [e', l.2] using this
      · by_cases h : p l
        · simp only [e', h, dite_true]
          exact qIdentity _ b
        · simp only [e', h, dite_false, map_zero]
    have hlt : (Finset.univ.filter fun l => e' l ≠ 0).card < Nat.find hex := by
      calc (Finset.univ.filter fun l => e' l ≠ 0).card
          ≤ ((Finset.univ.filter fun l => c l ≠ 0).erase l₀).card := by
            refine Finset.card_le_card fun l hl => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hp : p l := by
              by_contra h
              exact hl (by simp [e', h])
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp.2, (hFderivDistinct l).1 hp.1⟩
        _ < (Finset.univ.filter fun l => c l ≠ 0).card :=
            Finset.card_erase_lt_of_mem (by simp [hl₀])
        _ = Nat.find hex := hcard
    exact absurd (hminImpl e' hP) (not_le.2 hlt)
  obtain ⟨m, a, hm, hdetImpl⟩ := short X.K r {l // p l} v x' hind
  set W : Matrix {l // p l} {l // p l} X.K := Matrix.of fun b l => matrixNeNatAbs (v ∘ a b) (x' l) with hW
  set u : {l // p l} → X.K := fun b => matrixNeNatAbs (v ∘ a b) (x l₀) with hu
  have hAevalIdentity_6 : W.mulVec (fun l : {l // p l} => d l) = -u := by
    funext b
    have h := sumEqZero_52 v (a b) d x hdc hds
    rw [← Fintype.sum_subtype_add_sum_subtype p] at h
    have h2 : ∑ l : {l // ¬ p l}, d l * matrixNeNatAbs (v ∘ a b) (x l) = u b := by
      rw [Fintype.sum_eq_single ⟨l₀, fun h => h.2 rfl⟩]
      · simp [hd0Impl, u]
      · intro l hl
        have h0 : d l = 0 := by
          by_contra h0
          exact l.2 ⟨h0, fun e => hl (Subtype.ext e)⟩
        simp [h0]
    rw [h2] at h
    simp only [Matrix.mulVec, dotProduct, hW, Matrix.of_apply, Pi.neg_apply]
    have h3 : ∑ l : {l // p l}, matrixNeNatAbs (v ∘ a b) (x' l) * d l =
        ∑ l : {l // p l}, d l * matrixNeNatAbs (v ∘ a b) (x l) := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h3]
    exact eq_neg_of_add_eq_zero_left h
  have aevalElim_16 : (fun l : {l // p l} => d l) = (W.det)⁻¹ • Matrix.cramer W (-u) := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdetImpl
    rw [hAevalIdentity_6, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdetImpl, one_smul]
  have hXs : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hX
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk X.K (Fin X.m ⊕ Fin X.s) X.y hXs.indep
  have maxIdentity : ∀ n, G (G^[n] g) = G^[n + 1] g := fun n => (Function.iterate_succ_apply' G n g).symm
  have up : ∀ {n n' : ℕ} {z : X.K}, AlgOfSize (G^[n] g) X.y z → n ≤ n' →
      AlgOfSize (G^[n'] g) X.y z :=
    fun h hn => algOfSize h (hG.powLeSize hn le_rfl)
  have hsg : X.s ≤ g := le_trans (Nat.le_add_left _ _) hXs.card_le
  have hCardinalEqCard : Fintype.card (Fin (r + 1) → Fin k) ≤ G g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc k ^ (r + 1) ≤ (g + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hCardIdentity_97 : Fintype.card {l // p l} ≤ G g :=
    (Fintype.card_subtype_le p).trans hCardinalEqCard
  have hdegImpl : (r + 1) * k ≤ G g :=
    calc (r + 1) * k ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (g + 2) ^ (g + 2) := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hT : ∀ j, AlgOfSize (G^[1] g) X.y (X.T j) :=
    fun j => algOfSize (hXs.size.2.2 j) (hG.bLePow 1 g)
  have hx : ∀ l, AlgOfSize (G^[2] g) X.y (x l) := by
    intro l
    rw [← maxIdentity 1]
    refine (bGt.2.1 E (G^[1] g) (Fin (r + 1))).1 (X.T ∘ i) (x l) (fun j => hT (i j)) ?_
    let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
    refine ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨by simp, by simpa using Nat.one_le_two_pow⟩,
      by simp, ?_⟩
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (l j).2.le]
        _ = (r + 1) * k := by simp
        _ ≤ G^[1] g := hdegImpl
    · simp only [MvPolynomial.support_monomial, one_ne_zero, reduceIte, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [f, hxdef, existsSubalgebraAlgebraicIndependent]
  have injectiveWord : ∀ (b : {l // p l}) (l : Fin (r + 1) → Fin k),
      AlgOfSize (G^[3] g) X.y (matrixNeNatAbs (v ∘ a b) (x l)) := by
    intro b l
    rw [← maxIdentity 2]
    refine findInProof_7 X (G^[2] g) (m b) (v ∘ a b) (x l) (sizeBound_2 hX (hG.bLePow 2 g)) ?_ ?_ (hx l)
    · exact ((hm b).le.trans hCardIdentity_97).trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
    · exact fun j => ⟨hvImpl.1 _, fun t => algOfSize (hvImpl.2.2 _ t) (hG.bLePow 2 g)⟩
  have hneg : ∀ b, AlgOfSize (G^[4] g) X.y ((-u) b) := by
    intro b
    rw [← maxIdentity 3]
    exact (bGt.1 E (G^[3] g) _ _ (injectiveWord b l₀) (injectiveWord b l₀)).2.2.1
  have hcard4 : Fintype.card {l // p l} ≤ G^[4] g :=
    hCardIdentity_97.trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
  have hMatrixGt_4 : AlgOfSize (G^[5] g) X.y W.det := by
    rw [← maxIdentity 4]
    exact (bGt.2.1 E (G^[4] g) {l // p l}).2 W hcard4 fun b l =>
      up (n' := 4) (injectiveWord b l) (by norm_num)
  have hZModEqBy_6 : ∀ l, AlgOfSize (G^[5] g) X.y (W.updateCol l (-u)).det := by
    intro l
    rw [← maxIdentity 4]
    refine (bGt.2.1 E (G^[4] g) {l // p l}).2 _ hcard4 fun b l' => ?_
    by_cases h : l' = l
    · subst h; simpa using hneg b
    · rw [Matrix.updateCol_ne h]
      exact up (n' := 4) (injectiveWord b l') (by norm_num)
  have hinv : AlgOfSize (G^[6] g) X.y (W.det)⁻¹ := by
    rw [← maxIdentity 5]
    exact (bGt.1 E (G^[5] g) _ _ hMatrixGt_4 hMatrixGt_4).2.2.2.1
  have hint : ∀ n : ℤ, n.natAbs ≤ 1 → AlgOfSize (G^[7] g) X.y (n : X.K) := by
    intro n hn
    have h := (bGt.1 E (G^[2] g) _ _ (hx l₀) (hx l₀)).2.2.2.2.2 n (hn.trans Nat.one_le_two_pow)
    rw [maxIdentity 2] at h
    exact up h (by norm_num)
  refine ⟨d, fun h => by simpa [hd0Impl] using congrFun h l₀, hdc, hds, fun l => ?_⟩
  by_cases hl : p l
  · have e : d l = (W.det)⁻¹ * (W.updateCol ⟨l, hl⟩ (-u)).det := by
      have := congrFun aevalElim_16 ⟨l, hl⟩
      rw [Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul] at this
      exact this
    rw [e, ← maxIdentity 6]
    exact (bGt.1 E (G^[6] g) _ _ hinv (up (n' := 6) (hZModEqBy_6 _) (by norm_num))).2.1
  · by_cases h0 : l = l₀
    · subst h0
      simpa [hd0Impl] using hint 1 le_rfl
    · have : d l = 0 := by
        by_contra h
        exact hl ⟨h, h0⟩
      simpa [this] using hint 0 (by simp)


theorem liftCondition_106 : LiftCondition_122 := by
  intro expansion short G G' hlift bGt findInProof_7 X r g k v hX hvImpl hk
  by_cases h : ∃ i : Fin (r + 1) → Fin X.s, ArithmeticCondition_75 v (existsSubalgebraAlgebraicIndependent (k := k) (X.T ∘ i))
  · exact Or.inr h
  left
  push Not at h
  have hrs := rBound_28 expansion X hvImpl
  choose c hc0 hcc hcs hcz using fun i =>
    algOfSizeHxdef hlift.1 bGt findInProof_7 short X hX hvImpl hk hrs i (h i)
  let Z : (Fin (r + 1) → Fin X.s) × (Fin (r + 1) → Fin k) → X.K := fun p => c p.1 p.2
  obtain ⟨t, ht, hTMembership_3⟩ := algebraicIndependentMemRange X hrs Z
    (fun i => ⟨c i, hc0 i, fun l => ⟨(i, l), rfl⟩, hcs i⟩)
  refine ⟨X.s - r, t, Nat.sub_add_cancel hrs, ht, fun j => ?_, fun a j => ?_⟩
  · obtain ⟨⟨i, l⟩, e⟩ := hTMembership_3 j
    rw [← e]
    exact algOfSize (hcz i l) (hlift.le le_rfl (by norm_num))
  · obtain ⟨⟨i, l⟩, e⟩ := hTMembership_3 j
    rw [← e]
    exact hcc i l a


end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
