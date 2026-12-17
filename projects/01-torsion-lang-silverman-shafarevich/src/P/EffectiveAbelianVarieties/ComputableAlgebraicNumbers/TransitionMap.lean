import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.TacticMacroTactic3
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.AndNot

set_option linter.unusedSectionVars false

namespace ComputableAlgebraicNumbers

open ComputableAlgebraicNumbers.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

theorem submoduleGtSubalgebraMatrix_2 (φ : BaseIntNotPairCases) : submoduleInProof_43 (fun _ _ e v => φ.ValuationConditionConjCondition ∅ ∅ (powLeDist_2 e v) : ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition R ℕ) :=
  ((submoduleGtSubalgebraMatrix φ).subst (Int.castRingHom R)
    fun i => if i % 2 = 0 then X (i / 2) else C (supportEqUpdate (i / 2))).congr fun _ _ _ e x => iff_of_eq (by
      congr 1
      funext i
      rw [powLeDist_2]
      split_ifs <;> simp)

abbrev SubalgebraMatrixCarrier : Type := ℕ × ℕ × ℕ × ℕ × ℕ

def SubalgebraMatrixCondition_5 {S : Type} [CommRing S] (t : SubalgebraMatrixCarrier) (w : ℕ → S) : Prop :=
  w t.1 * w t.2.1 + w t.2.2.1 = w t.2.2.2.1 + t.2.2.2.2

def varNat (t : SubalgebraMatrixCarrier) : BaseIntNotPairCases := .eq (.add (.mul (.var (2 * t.1 + 1)) (.var (2 * t.2.1 + 1)))
  (.var (2 * t.2.2.1 + 1))) (.add (.var (2 * t.2.2.2.1 + 1)) (.nat t.2.2.2.2))

def foldrNot (L : List SubalgebraMatrixCarrier) (φ : BaseIntNotPairCases) : BaseIntNotPairCases := L.foldr (fun t s => .not (.and (varNat t) s.not)) φ

theorem iffFoldrNot {K : Type} [Field K] (L : List SubalgebraMatrixCarrier) (φ : BaseIntNotPairCases) (v : ℕ → K) : (foldrNot L φ).ValuationConditionConjCondition ∅ ∅ v ↔
    ((∀ t ∈ L, SubalgebraMatrixCondition_5 t fun i => v (2 * i + 1)) → φ.ValuationConditionConjCondition ∅ ∅ v) := by
  induction L with
  | nil => simp [foldrNot]
  | cons t L ih =>
    rw [List.forall_mem_cons, and_imp, ← ih]
    exact not_and_not_right

theorem surjInProof {K : Type} [Field K] {w : ℕ → K} (h : ∀ t, SubalgebraMatrixCondition_5 t (supportEqUpdate (R := R)) → SubalgebraMatrixCondition_5 t w) :
    ∃ e : R →+* K, ∀ i, e (supportEqUpdate i) = w i := by
  choose g hg using AlgebraicNumbersSurjSurjectiveClass.surj (R := R)
  have z : w (g 0) = 0 := by simpa [SubalgebraMatrixCondition_5] using h (g 0, g 0, g 0, g 0, 0) (by simp [SubalgebraMatrixCondition_5, hg])
  have o : w (g 1) = 1 := by simpa [SubalgebraMatrixCondition_5, z] using h (g 0, g 0, g 1, g 0, 1) (by simp [SubalgebraMatrixCondition_5, hg])
  exact ⟨{ toFun a := w (g a)
           map_one' := o
           map_zero' := z
           map_mul' a b := by
             simpa [SubalgebraMatrixCondition_5, z, eq_comm] using h (g a, g b, g 0, g (a * b), 0) (by simp [SubalgebraMatrixCondition_5, hg])
           map_add' a b := by
             simpa [SubalgebraMatrixCondition_5, o, eq_comm] using h (g 1, g a, g b, g (a + b), 0) (by simp [SubalgebraMatrixCondition_5, hg]) },
    fun i => by simpa [SubalgebraMatrixCondition_5, z] using h (g 0, g 0, g (supportEqUpdate i), i, 0) (by simp [SubalgebraMatrixCondition_5, hg])⟩

theorem existsIsAlgClosedFoldrNot {φ : BaseIntNotPairCases} (h : ∀ (c : subringMvPolynomial_2 R) v, φ.ValuationConditionConjCondition ∅ ∅ (powLeDist_2 c.e v)) : ∃ L : List SubalgebraMatrixCarrier,
    (∀ t ∈ L, SubalgebraMatrixCondition_5 t (supportEqUpdate (R := R))) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (v : ℕ → K),
      (foldrNot L φ).ValuationConditionConjCondition ∅ ∅ v := by
  obtain ⟨C, h1, h2⟩ := (submoduleGtSubalgebraMatrix φ).negDotProduct
  let p (t : SubalgebraMatrixCarrier) : MvPolynomial ℕ ℤ := X (2 * t.1 + 1) * X (2 * t.2.1 + 1) + X (2 * t.2.2.1 + 1) -
    (X (2 * t.2.2.2.1 + 1) + (t.2.2.2.2 : MvPolynomial ℕ ℤ))
  have hp {K : Type} [Field K] (v : ℕ → K) (t) : p t ∈ RingHom.ker (eval₂Hom (Int.castRingHom K) v) ↔
      SubalgebraMatrixCondition_5 t fun i => v (2 * i + 1) := by simp [p, SubalgebraMatrixCondition_5, sub_eq_zero]
  obtain ⟨S, hS⟩ := cInclusion h1 (α := {t // SubalgebraMatrixCondition_5 t (supportEqUpdate (R := R))})
    (U := fun t => PrimeSpectrum.basicOpen (p t.1))
    (fun _ => PrimeSpectrum.isConstructible_basicOpen) fun q hq => by
      obtain ⟨K, _, _, x, e⟩ := ringHomEqAsIdeal q
      by_contra n
      obtain ⟨f, hf⟩ := surjInProof (R := R) (w := fun i => x (2 * i + 1)) fun t ht =>
        (hp x t).1 (by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun u => m (e.ge u)⟩))
      refine (h2 K (Int.castRingHom K) x).2 (by rwa [show q = ⟨_, _⟩ from PrimeSpectrum.ext e.symm] at hq) ?_
      convert h ⟨K, f⟩ fun i => x (2 * i) using 1
      funext i
      rw [powLeDist_2, hf]
      split_ifs <;> congr 1 <;> omega
  refine ⟨S.toList.map Subtype.val, fun t ht => ?_, fun K _ _ v => (iffFoldrNot _ _ _).2 fun k =>
    by_contra fun n => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    exact s.2
  · obtain ⟨t, m, u⟩ := Set.mem_iUnion₂.1 (hS ((h2 K (Int.castRingHom K) v).1 n))
    exact u ((hp v _).2 (k _ (List.mem_map_of_mem (Finset.mem_toList.2 m))))

theorem frameInProof.valid {P : A → ∀ c : subringMvPolynomial_2 R, (ℕ → c.Ω) → Prop} (h : frameInProof subringMvPolynomial_2.e P) :
    REPred fun a => ∀ c v, P a c v := by
  obtain ⟨φ, hφ, h⟩ := h
  have d := AlgebraicNumbersSurjSurjectiveClass.comp (R := R)
  have h1 : ComputablePred fun t : SubalgebraMatrixCarrier => SubalgebraMatrixCondition_5 t fun i => algebraMap R AlgebraicNumbers (supportEqUpdate i) :=
    affineHeightIdeal.computablePredIdentity (affineHeightIdeal.computableGtAdd_2 (affineHeightIdeal.computableGtMul_2 (d.comp (by fun_prop)) (d.comp (by fun_prop))) (d.comp (by fun_prop)))
      (affineHeightIdeal.computableGtAdd_2 (d.comp (by fun_prop)) (affineHeightIdeal.computableGtAlgebraicNumbers_2 (by fun_prop)))
  have v {g : SubalgebraMatrixCarrier → ℕ} (hg : Computable g) : Computable fun t => (VarNatNegPairCases.var (2 * g t + 1)).encodeBound_2 :=
    affineHeightIdeal.computableGtPair (.const 0) (affineHeightIdeal.add (affineHeightIdeal.mul (.const 2) hg) (.const 1))
  have h2 : Computable fun t : SubalgebraMatrixCarrier => (varNat t).encodeBound_2 :=
    affineHeightIdeal.computableGtPair (.const 0) (affineHeightIdeal.computableGtPair (affineHeightIdeal.computableGtPair (.const 2) (affineHeightIdeal.computableGtPair (affineHeightIdeal.computableGtPair (.const 3)
      (affineHeightIdeal.computableGtPair (v .fst) (v (affineHeightIdeal.computableGt .snd)))) (v (affineHeightIdeal.computableGt (affineHeightIdeal.snd .snd)))))
      (affineHeightIdeal.computableGtPair (.const 2) (affineHeightIdeal.computableGtPair (v (affineHeightIdeal.computableGt (affineHeightIdeal.snd (affineHeightIdeal.snd .snd))))
        (affineHeightIdeal.computableGtPair (.const 1) (affineHeightIdeal.snd (affineHeightIdeal.snd (affineHeightIdeal.snd .snd)))))))
  have h3 : Computable fun x : A × List SubalgebraMatrixCarrier => (foldrNot x.2 (φ x.1)).encodeBound_2 :=
    (affineHeightIdeal.foldr Computable.snd (h := fun _ t s => Nat.pair 3 (Nat.pair 4
      (Nat.pair (varNat t).encodeBound_2 (Nat.pair 3 s)))) (s := fun x => (φ x.1).encodeBound_2)
      (affineHeightIdeal.computableGtPair (.const 3) (affineHeightIdeal.computableGtPair (.const 4) (affineHeightIdeal.computableGtPair (h2.comp (affineHeightIdeal.computableGt Computable.snd))
        (affineHeightIdeal.computableGtPair (.const 3) (affineHeightIdeal.snd Computable.snd))))) (hφ.comp Computable.fst)).of_eq fun x => by
      rw [foldrNot]
      induction x.2 with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have e (t : SubalgebraMatrixCarrier) : (SubalgebraMatrixCondition_5 t fun i => algebraMap R AlgebraicNumbers (supportEqUpdate i)) ↔ SubalgebraMatrixCondition_5 t (supportEqUpdate (R := R)) := by
    rw [SubalgebraMatrixCondition_5, SubalgebraMatrixCondition_5, ← (AlgebraicNumbersSurjSurjectiveClass.inj (R := R)).eq_iff]
    simp
  refine (OptionToListOptionSomeIffTheory.rEPredGt_5 (OptionToListOptionSomeIffTheory.rEPredGt (affineHeightIdeal.computablePredGt_3 (r := fun _ t => SubalgebraMatrixCondition_5 t fun i => algebraMap R AlgebraicNumbers (supportEqUpdate i))
    (affineHeightIdeal.computablePredGt h1 Computable.snd) Computable.snd).to_re
    (rEPredIsAlgClosed h3))).of_eq fun a => ⟨?_, fun k => ?_⟩
  · rintro ⟨L, k1Impl, k2Impl⟩ c v
    refine (h a c v).2 ((iffFoldrNot _ _ _).1 (k2Impl c.Ω _) fun t ht => ?_)
    have o (i : ℕ) : powLeDist_2 c.e v (2 * i + 1) = c.e (supportEqUpdate i) := by
      rw [powLeDist_2, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    simpa [SubalgebraMatrixCondition_5, o] using congrArg c.e ((e t).1 (k1Impl t ht))
  · obtain ⟨L, k1Impl, k2Impl⟩ := existsIsAlgClosedFoldrNot fun c v => (h a c v).1 (k c v)
    exact ⟨L, fun t ht => (e t).2 (k1Impl t ht), k2Impl⟩

omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem getDIdentity_9 (ι : Type) [Finite ι] : ∃ (n : ι → ℕ) (l : List (Option ι)),
    ∀ k, l.getD (n k) none = some k := by
  obtain ⟨r, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨fun k => σ k, List.ofFn fun j => some (σ.symm j), fun k => by simp⟩

theorem IsHomogeneousCondition.valid [Finite ι] {P : A → ∀ c : subringMvPolynomial_2 R, (ι → c.Ω) → Prop} (h : IsHomogeneousCondition subringMvPolynomial_2.e P) :
    REPred fun a => ∀ c x, P a c x := by
  obtain ⟨n, l, hn⟩ := getDIdentity_9 ι
  refine (h n).valid.of_eq fun a => ⟨fun k c x => ?_, fun k c v => k c _⟩
  simpa only [hn, Option.elim] using k c fun i => (l.getD i none).elim 0 x

theorem IsHomogeneousCondition.lift [Finite ι] [∀ i, IsAlgClosed (Ω i)] {P : A → ∀ i, (ι → Ω i) → Prop} (h : IsHomogeneousCondition e P) :
    ∃ Q : A → ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition R ι, IsHomogeneousCondition subringMvPolynomial_2.e (fun a c x => Q a c.Ω c.e x) ∧ (∀ a, submoduleInProof_43 (Q a)) ∧
      ∀ a i x, P a i x ↔ Q a (Ω i) (e i) x := by
  obtain ⟨n, l, hn⟩ := getDIdentity_9 ι
  obtain ⟨φ, hφ, h⟩ := h n
  refine ⟨fun a _ _ e x => (φ a).ValuationConditionConjCondition ∅ ∅ (powLeDist_2 e fun i => (l.getD i none).elim 0 x), ?_,
    fun a => ?_, fun a i x => ?_⟩
  · have b : frameInProof subringMvPolynomial_2.e fun a (c : subringMvPolynomial_2 R) v => (φ a).ValuationConditionConjCondition ∅ ∅ (powLeDist_2 c.e v) := ⟨φ, hφ, fun _ _ _ => .rfl⟩
    have k : IsHomogeneousCondition subringMvPolynomial_2.e fun a (c : subringMvPolynomial_2 R) (x : Option ι → c.Ω) =>
        (φ a).ValuationConditionConjCondition ∅ ∅ (powLeDist_2 c.e fun i => x (l.getD i none)) := fun m =>
      (b.supportEqAlgebraMap (g := fun y => (l.map m).getD y.2 (m none))
        (affineHeightIdeal.computableGtGetD (.const _) Computable.snd (.const _))).congr fun _ _ _ => by
          simp only [List.getD_map]
    exact k.subst (t := fun o _ _ x => o.elim 0 x) fun o => by
      cases o
      exacts [matrixInProof_24.aevalIff, matrixInProof_24.existsArithmeticAbelianHeights _]
  · refine ((submoduleGtSubalgebraMatrix_2 (φ a)).subst (RingHom.id R) fun i => (l.getD i none).elim 0 X).congr
      fun _ _ _ e x => iff_of_eq ?_
    congr 2
    funext i
    cases l.getD i none <;> simp
  · simpa only [hn, Option.elim] using h a i fun i => (l.getD i none).elim 0 x

theorem IsHomogeneousCondition.def [Finite ι] {P : A → ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition R ι} (h : IsHomogeneousCondition subringMvPolynomial_2.e fun a c x => P a c.Ω c.e x) (a : A) :
    submoduleInProof_43 (P a) := by
  obtain ⟨Q, -, h2, h3⟩ := h.lift
  exact (h2 a).congr fun K _ _ e x => (h3 a ⟨K, e⟩ x).symm

variable {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {ε : AlgebraicNumbers →+* K}

theorem IsHomogeneousCondition.decide [Finite ι] {P : A → (ι → K) → Prop}
    (h : IsHomogeneousCondition (Ω := fun _ => K) (SingletonEmbeddingFamily ε) fun a _ x => P a x) : ComputablePred fun a => ∀ x, P a x := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  have t (a) (c : subringMvPolynomial_2 AlgebraicNumbers) : (∀ x, P a x) ↔ ∀ x, Q a c.Ω c.e x :=
    (forall_congr' (h3 a ⟨⟩)).trans (submoduleInProof_43.transfer (P := fun Ω _ e => ∀ x, Q a Ω e x)
      (submoduleInProof_43.all (P := fun Ω _ e _ x => Q a Ω e x) ((h2 a).reindexImpl Sum.inr)) fun _ => by simp)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨h1.valid.of_eq fun a =>
    ⟨fun k => (t a ⟨K, ε⟩).2 (k _), fun k c => (t a c).1 k⟩,
    (IsHomogeneousCondition.all (ι := Empty) (P := fun a c _ x => Q a c.Ω c.e x)
      (h1.reindexImpl Sum.inr)).negDotProduct.valid.of_eq fun a =>
    ⟨fun k m => k ⟨K, ε⟩ Empty.elim ((t a _).1 m), fun k c _ m => k ((t a c).2 m)⟩⟩

theorem IsHomogeneousCondition.relativeInequalityAtEmpty {P : A → Prop}
    (h : IsHomogeneousCondition (Ω := fun _ => K) (SingletonEmbeddingFamily ε) fun a _ (_ : Empty → K) => P a) : ComputablePred P :=
  (IsHomogeneousCondition.decide (P := fun a _ => P a) h).of_eq fun _ => ⟨fun k => k Empty.elim, fun k _ => k⟩

theorem IsHomogeneousCondition.transitionMapImpl [Finite ι] (f : K →+* K') {P : A → (ι → K') → Prop}
    (h : IsHomogeneousCondition (Ω := fun _ => K') (SingletonEmbeddingFamily (f.comp ε)) fun a _ x => P a x) :
    IsHomogeneousCondition (Ω := fun _ => K) (SingletonEmbeddingFamily ε) fun a _ x => P a fun k => f (x k) := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  exact (h1.pull fun _ : PUnit.{2} => ⟨K, ε⟩).congr fun a i x =>
    ((h2 a).map f ε x).symm.trans (h3 a i _).symm

theorem IsHomogeneousCondition.cardBound {P : ∀ (L : Type) [Field L], (subringInProof_16 →+* L) → Prop}
    (h : IsHomogeneousCondition subringMvPolynomial_2.e fun (_ : Unit) c (_ : Empty → c.Ω) => P c.Ω c.e)
    (k : P K (ε.comp (algebraMap subringInProof_16 AlgebraicNumbers))) : ComputableCondition_4 id fun M : ℕ => M ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : subringInProof_16 →+* L), (M : L) ≠ 0 → P L e := by
  have : CharZero K := charZero_of_injective_ringHom ε.injective
  refine ComputableCondition_4.existsEncArr ((OptionToListOptionSomeIffTheory.rEPredGt (affineHeightIdeal.computablePredIdentity Computable.id (.const 0)).not.to_re
    (((matrixInProof_24.contDiffAtEqFderiv_2 Computable.id).eq matrixInProof_24.aevalIff).negDotProduct.instMaxInProof (h.comp (.const ()))).valid).of_eq fun M =>
      and_congr_right' ⟨fun m L _ _ e => m ⟨L, e⟩ Empty.elim, fun m c _ => m c.Ω c.e⟩) ?_
  have : @Algebra.IsAlgebraic ℤ subringInProof_16 _ _ (Ring.toIntAlgebra _) :=
    ⟨fun x => (integralClosure.isIntegral x).isAlgebraic⟩
  exact submoduleInProof_43.cardBound (IsHomogeneousCondition.def (P := fun _ L _ e _ => P L e) h ())
    (ε.injective.comp Subtype.val_injective) k

theorem commuteInProof.aevalEqU [Finite ι] {Z : (ι → K) → Prop} (h : commuteInProof ε Z) : ComputableCondition_4 id fun X : List AlgebraicNumbers =>
    ∀ σ : RingAut K, (∀ x ∈ X, σ (ε x) = ε x) → ∀ y, Z y → Z fun k => σ (y k) := by
  obtain ⟨n, l, hn⟩ := getDIdentity_9 ι
  obtain ⟨φ, -, h⟩ := h n
  refine ComputableCondition_4.val ((List.range ((φ ()).encodeBound_2 + 1)).map supportEqUpdate) fun σ k y m => ?_
  have a := h () ⟨⟩ fun i => (l.getD i none).elim 0 y
  have b := h () ⟨⟩ fun i => σ ((l.getD i none).elim 0 y)
  simp only [hn, Option.elim_some] at a b
  refine b.2 ((ToReREPredTheory.iffEncodeBound _ fun i hi => ?_).1
    (((submoduleGtSubalgebraMatrix (φ ())).map (σ : K →+* K) (Int.castRingHom K) _).2 (a.1 m)))
  simp only [powLeDist_2]
  split_ifs
  · rfl
  · exact k _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

end ComputableAlgebraicNumbers
