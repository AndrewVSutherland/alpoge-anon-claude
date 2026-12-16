module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial
open Fintype (card)

namespace DualConditionLiftCondition_5

section PairFilterLogUpdateCommData

variable {σ τ : Type}

theorem boundedDegree {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem boundedDegreeRename {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem algOfSize {K : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, boundedDegree hg hb, hx⟩

theorem algOfSizeIff {K : Type} [CommRing K] {g : ℕ} {y : τ → K} {x : K} (e : σ ≃ τ)
    (h : AlgOfSize g y x) : AlgOfSize g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  refine ⟨rename (Option.map e.symm) H, ?_, boundedDegreeRename (Option.map_injective e.symm.injective) hb, ?_⟩
  · exact (rename_injective _ (Option.map_injective e.symm.injective)).ne_iff' (map_zero _) |>.mpr hH
  · have hcomp : (fun o : Option σ => o.elim x (y ∘ e)) ∘ Option.map e.symm = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hcomp]
    exact hx

theorem isAlgebraicIntermediateField {K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  obtain ⟨H, hH, -, hzeroImpl⟩ := h
  have hind := (hy.option_iff_transcendental x).mpr hx
  apply hH
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  apply hind
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hzeroImpl

end PairFilterLogUpdateCommData

section EvaluationFoldrAppendTheory

variable {σ τ R : Type} [CommRing R]

theorem pderivEqRename_2 {f : σ → τ} (hf : Function.Injective f) (k : σ) (p : MvPolynomial σ R) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply, hf.eq_iff]
    split_ifs <;> simp

theorem mvPolynomialEqZero_36 {f : σ → τ} {l : τ} (hl : ∀ k, f k ≠ l) (p : MvPolynomial σ R) :
    pderiv l (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, (hl i).symm]

theorem aevalIdentity_53 {F : Type} [Field F] [Fintype σ] [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (u z : τ → F) (P : MvPolynomial σ ℤ) :
    ∑ l, u l * aeval z (pderiv l (rename f P)) = ∑ k, u (f k) * aeval (z ∘ f) (pderiv k P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun l _ hl => ?_,
    Finset.sum_image fun a _ b _ hab => hf hab]
  · simp [pderivEqRename_2 hf, aeval_rename]
  · rw [mvPolynomialEqZero_36 fun k hk => hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩), map_zero, mul_zero]

variable {γ F : Type} [Field F]

theorem mvPolynomialEqAeval_5 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) = aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, aeval_X, hp, Sum.elim_inl, Sum.elim_inr, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem pderivEqAeval_4 (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl j => simp [Derivation.leibniz, hp]
    | inr s =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply,
        Sum.inr.injEq, map_add]
      split_ifs <;> simp

end EvaluationFoldrAppendTheory

section MeasureProdCondition

variable {σ : Type} (S : MvPolynomialSmallAevalIsLeftData σ) (ν : Type)

def elimInl_25 : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

theorem injectiveElimInl_2 : Function.Injective (elimInl_25 S ν) := by
  rintro (a | a) (b | b) h <;> simp_all [elimInl_25]

theorem elimIdentity_90 {K : Type} (c : S.γ → K) (x : σ ⊕ ν → K) :
    Sum.elim c x ∘ elimInl_25 S ν = Sum.elim c (x ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

def disjSumInProof_3 : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

variable {ν}

def mvPolynomialInProof_766 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ
  | .inl j => rename Sum.inl (S.H j)
  | .inr (.inl s) => rename (elimInl_25 S ν) (S.R s)
  | .inr (.inr n) => rename Sum.inr (ρ n)

variable {S}

theorem boundedDegreeMvPolynomial_67 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded g (ρ i)) (hS : S.CardNatAbsCondition g) :
    ∀ i, Bounded g (mvPolynomialInProof_766 S ρ i)
  | .inl j => boundedDegreeRename Sum.inl_injective (hS.2.1 j)
  | .inr (.inl s) => boundedDegreeRename (injectiveElimInl_2 S ν) (hS.2.2 s)
  | .inr (.inr n) => boundedDegreeRename Sum.inr_injective (hρ n)

theorem disjSumMvPolynomial_2 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F : Type} [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {c : S.γ → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hx : TangentImpl ρ x v) (hS : S.RelativeInequalityAt c (x ∘ Sum.inl)) :
    AevalPderivCondition (disjSumInProof_3 S ν) (mvPolynomialInProof_766 S ρ) (Sum.elim c x) := by
  refine ⟨?_, fun u hu hlinImpl => ?_⟩
  · rintro (j | s | n) hi
    · simpa [mvPolynomialInProof_766, aeval_rename] using hS.1.1 j (by simpa [disjSumInProof_3] using hi)
    · rw [mvPolynomialInProof_766, aeval_rename, elimIdentity_90, ← mvPolynomialEqAeval_5]
      exact hS.2.1 s (by simpa [disjSumInProof_3] using hi)
    · simpa [mvPolynomialInProof_766, aeval_rename] using hx.1 n
  have h1 : ∀ j, u (.inl j) = 0 := by
    have := hS.1.2 (u ∘ Sum.inl) (fun j hj => hu _ (by simp [disjSumInProof_3, hj])) fun j hj => by
      have h := hlinImpl (.inl j) (by simp [disjSumInProof_3, hj])
      rw [mvPolynomialInProof_766, aevalIdentity_53 Sum.inl_injective] at h
      simpa using h
    exact fun j => congrFun this j
  have h2 : ∀ s, u (.inr (.inl s)) = 0 := by
    have := hS.2.2 (fun s => u (.inr (.inl s))) (fun s hs => hu _ (by simp [disjSumInProof_3, hs])) fun s hs => by
      have h := hlinImpl (.inr (.inl s)) (by simp [disjSumInProof_3, hs])
      rw [mvPolynomialInProof_766, aevalIdentity_53 (injectiveElimInl_2 S ν), elimIdentity_90, Fintype.sum_sum_type] at h
      simpa [elimInl_25, h1, pderivEqAeval_4, mvPolynomialEqAeval_5] using h
    exact fun s => congrFun this s
  have h3 : ∀ n, u (.inr (.inr n)) = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (v := fun n => u (.inr (.inr n))) (funext fun n => by
      have h := hlinImpl (.inr (.inr n)) (by simp [disjSumInProof_3])
      rw [mvPolynomialInProof_766, aevalIdentity_53 Sum.inr_injective, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec, dotProduct, h2, mul_comm] using h)
    exact fun n => congrFun this n
  funext i
  rcases i with j | s | n
  exacts [h1 j, h2 s, h3 n]

end MeasureProdCondition

section Bounds

variable {G G' : ℕ → ℕ}

theorem mulBoundInProof_407 (hG : ValuationCondition G) (b : ℕ) : 5 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 5 * b ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem powBoundInProof_6 (hG : ValuationCondition G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun b => (by omega : b ≤ 5 * b).trans (mulBoundInProof_407 hG b)) k _

theorem mulBoundInProof_285 (h : Lift G G') (g : ℕ) : 5 * g ≤ G' g :=
  (mulBoundInProof_407 h.1 g).trans ((powBoundInProof_6 h.1 (by norm_num : 1 ≤ 99) g).trans (h.2 g))

theorem mulBoundInProof_473 (h : Lift G G') (g : ℕ) : G (2 * g) ≤ G' g := by
  have h2 : G (2 * g) ≤ G^[2] g :=
    h.1.1 ((by omega : 2 * g ≤ 5 * g).trans (mulBoundInProof_407 h.1 g))
  exact h2.trans ((powBoundInProof_6 h.1 (by norm_num : 2 ≤ 99) g).trans (h.2 g))

end Bounds

section FilterCondition

variable {σ : Type} (S : MvPolynomialSmallAevalIsLeftData σ) (ν : Type)

def cardLead : S.U ⊕ S.T ≃ disjSumInProof_3 S ν :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨.inl j.1, by simp [disjSumInProof_3]⟩) fun s => ⟨.inr (.inl s.1), by simp [disjSumInProof_3]⟩)
    ⟨by rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> simp_all [Subtype.ext_iff], by
      rintro ⟨j | s | n, h⟩
      · exact ⟨.inl ⟨j, by simpa [disjSumInProof_3] using h⟩, rfl⟩
      · exact ⟨.inr ⟨s, by simpa [disjSumInProof_3] using h⟩, rfl⟩
      · simp [disjSumInProof_3] at h⟩

theorem disjSumEqInl {K : Type} (w : S.γ ⊕ (σ ⊕ ν) → K) :
    (fun t : disjSumInProof_3 S ν => w t) ∘ cardLead S ν = S.vEqAlgebraicIndependent (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

end FilterCondition

section Basis

variable {K α β γ ι : Type} [Field K] [CharZero K]

theorem isTranscendenceBasisGen [Finite ι] (a : α → K) (b : β → K) (c : γ → K) (w : ι → K)
    (hind : AlgebraicIndependent ℚ (Sum.elim a b)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j)) (hw : gen w = ⊤)
    (hK : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))) (w l)) :
    IsTranscendenceBasis (gen c) b := by
  set infinitePlaceInProof := IntermediateField.adjoin ℚ (Set.range a)
  have hswap : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by
    funext z
    cases z <;> rfl
  have hb₀ : AlgebraicIndependent infinitePlaceInProof b := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hswap ▸ hind.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap))).2
  have hle : infinitePlaceInProof ≤ gen c := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  let _ : Algebra infinitePlaceInProof (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower infinitePlaceInProof (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic infinitePlaceInProof (gen c) := ⟨fun z => by
    have hclImpl : gen c ≤ (algebraicClosure infinitePlaceInProof K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact mem_algebraicClosure_iff.mpr (hc j))
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom infinitePlaceInProof (gen c) K) Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp (hclImpl z.2))⟩
  have hb : AlgebraicIndependent (gen c) b := hb₀.extendScalars (gen c)
  refine hb.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp ?_)
  set L := IntermediateField.adjoin (gen c) (Set.range b)
  set κ₁ := IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))
  have hle₁ : κ₁ ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i | i, rfl⟩
    · show a i ∈ L
      exact L.algebraMap_mem ⟨a i, ha i⟩
    · show b i ∈ L
      exact IntermediateField.subset_adjoin (gen c) (Set.range b) (Set.mem_range_self i))
  let φ : κ₁ →+* L :=
    { toFun := fun z => ⟨z, hle₁ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra κ₁ L := φ.toAlgebra
  have : IsScalarTower κ₁ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hclImpl : gen w ≤ (algebraicClosure κ₁ K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact mem_algebraicClosure_iff.mpr (hK l))
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic κ₁ z := mem_algebraicClosure_iff.mp (hclImpl (by rw [hw]; trivial))
  have hinj : Function.Injective (algebraMap κ₁ L) := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  exact hz.extendScalars hinj

end Basis

end DualConditionLiftCondition_5

open DualConditionLiftCondition_5 in
theorem hGGHcard : DualConditionLiftCondition_5 := by
  intro dual lift etale G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ hLogLeZ htan hat
  classical
  have hEt : SizeCalculus.CharZeroMvPolynomialCondition_2 G := hL.2.2.2.2.2.2.2.2.2.1
  have hAlgebraMapIdentity_20 := disjSumMvPolynomial_2 htan hat
  obtain ⟨K, _, _, w, hgen, hspec, hzeroImpl, hind⟩ :=
    lift (S.γ ⊕ (σ ⊕ ν)) F (disjSumInProof_3 S ν) (mvPolynomialInProof_766 S ρ) (Sum.elim c x) hAlgebraMapIdentity_20
  have hHspecIdentity_2 : AevalPderivCondition (disjSumInProof_3 S ν) (mvPolynomialInProof_766 S ρ) w :=
    etale _ K F (disjSumInProof_3 S ν) (mvPolynomialInProof_766 S ρ) w (Sum.elim c x) hspec hzeroImpl hAlgebraMapIdentity_20
  have transcendentalAlgebraMap_9 : AlgebraicIndependent ℚ (S.vEqAlgebraicIndependent (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) := by
    rw [← disjSumEqInl]
    exact hind.comp _ (cardLead S ν).injective
  have hcardJ : card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
    rw [Fintype.card_sum]
    have := hLogLeZ.1
    omega
  have hsize : ∀ l, AlgOfSize (G' g) (S.vEqAlgebraicIndependent (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) (w l) := fun l => by
    have h := hEt (2 * g) _ K (disjSumInProof_3 S ν) (mvPolynomialInProof_766 S ρ) w hcardJ
      (fun i _ => boundedDegree (by omega) (boundedDegreeMvPolynomial_67 hρ hLogLeZ i)) hHspecIdentity_2 l
    have h' := algOfSizeIff (cardLead S ν) h
    rw [disjSumEqInl] at h'
    exact algOfSize (mulBoundInProof_473 hGG' g) h'
  have hSpecialisesIdentity_11 : Specialises (w ∘ Sum.inl) c := fun f hf => by
    have := hspec (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have hAevalIdentity_147 : ∀ j ∉ S.U, aeval (w ∘ Sum.inl) (S.H j) = 0 := fun j hj => by
    have := hzeroImpl (.inl j) (by simpa [disjSumInProof_3] using hj)
    rwa [mvPolynomialInProof_766, aeval_rename] at this
  have hInlEqEtale : AevalPderivCondition S.U S.H (w ∘ Sum.inl) := etale S.γ K F S.U S.H (w ∘ Sum.inl) c hSpecialisesIdentity_11 hAevalIdentity_147 hat.1
  let eT : Fin (card S.T) ≃ S.T := (Fintype.equivFin S.T).symm
  let a : S.U → K := fun j => w (.inl j)
  let b : Fin (card S.T) → K := fun i => w (.inr (.inl (eT i)))
  have hab : Sum.elim a b = S.vEqAlgebraicIndependent (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) ∘ Equiv.sumCongr (Equiv.refl _) eT := by
    funext z
    cases z <;> rfl
  have hAlgebraicIndependentEqBy_5 : AlgebraicIndependent ℚ (Sum.elim a b) := by
    rw [hab]
    exact transcendentalAlgebraMap_9.comp _ (Equiv.injective _)
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl)) b := by
    refine isTranscendenceBasisGen a b (w ∘ Sum.inl) w hAlgebraicIndependentEqBy_5
      (fun j => IntermediateField.subset_adjoin ℚ _ ⟨j.1, rfl⟩) (fun j => ?_) hgen fun l => ?_
    · exact isAlgebraicIntermediateField (hAlgebraicIndependentEqBy_5.comp Sum.inl Sum.inl_injective)
        (hEt g S.γ K S.U S.H (w ∘ Sum.inl) hLogLeZ.1 (fun i _ => hLogLeZ.2.1 i) hInlEqEtale j)
    · rw [hab] at hAlgebraicIndependentEqBy_5 ⊢
      exact isAlgebraicIntermediateField hAlgebraicIndependentEqBy_5 (algOfSizeIff _ (hsize l))
  obtain ⟨D, isLeftInProof_7, hSpanGtWithLp⟩ := dual K (gen (w ∘ Sum.inl)) _ b hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    have htop : IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (by rw [hgen]; trivial)
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range w)
  let X : FieldCharZeroCharZeroContractionData :=
    { K := K, κ := gen (w ∘ Sum.inl), contractionInProof := IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
      fg := hfg, s := card S.T, T := b, basis := hbasis, D := D, vertical := isLeftInProof_7, dual := hSpanGtWithLp }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, eT, fun i => rfl, ⟨transcendentalAlgebraMap_9, rfl, ?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hgen
  · have hU : card S.U ≤ card S.γ := by
      rw [Fintype.card_coe]
      exact S.U.card_le_univ
    have hT : card S.T ≤ card σ := by
      rw [Fintype.card_coe]
      exact S.T.card_le_univ
    have h5 := mulBoundInProof_285 hGG' g
    have := hLogLeZ.1
    simp only [Fintype.card_sum] at hcard ⊢
    show card S.U + card S.T + card S.γ + (card σ + card ν) + card S.T ≤ G' g
    omega
  · exact ⟨fun j => hsize _, fun l => hsize _, fun i => hsize _⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hspec
  · have := hzeroImpl (.inr (.inr i)) (by simp [disjSumInProof_3])
    rwa [mvPolynomialInProof_766, aeval_rename] at this

end Arithmetic.V.EffectiveForm.Field
