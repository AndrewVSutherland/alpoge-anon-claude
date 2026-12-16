import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.RelativeInequalityAt

namespace ComputableAlgebraicNumbers

open ComputableAlgebraicNumbers.K MvPolynomial

theorem submoduleGtEval {ι : Type} {f g : VarNatNegPairCases}
    (hf : submoduleInProof_43 (fun _ _ _ x => x none = f.eval fun i => x (some i) : ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition ℤ (Option ℕ)))
    (hg : submoduleInProof_43 (fun _ _ _ x => x none = g.eval fun i => x (some i) : ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition ℤ (Option ℕ))) (s : ℕ → ι)
    {Q : ∀ (Ω : Type) [Field Ω], (ι → Ω) → Ω → Ω → Prop}
    (hQ : submoduleInProof_43 (fun Ω _ _ x => Q Ω (fun i => x (.inl i)) (x (.inr true)) (x (.inr false)) :
      ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition ℤ (ι ⊕ Bool))) :
    submoduleInProof_43 (fun Ω _ _ x => Q Ω x (f.eval fun i => x (s i)) (g.eval fun i => x (s i)) : ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition ℤ ι) :=
  (submoduleInProof_43.ex (P := fun Ω _ _ x (y : Bool → Ω) => (y true = f.eval fun i => x (s i)) ∧
      (y false = g.eval fun i => x (s i)) ∧ Q Ω x (y true) (y false))
    ((hf.reindexImpl fun o => o.elim (.inr true) fun i => .inl (s i)).depGt
      ((hg.reindexImpl fun o => o.elim (.inr false) fun i => .inl (s i)).depGt hQ))).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, a, b, c⟩ => a ▸ b ▸ c, fun c => ⟨fun t => cond t _ _, rfl, rfl, c⟩⟩

theorem submoduleEqEval (t : VarNatNegPairCases) :
    submoduleInProof_43 (fun _ _ _ x => x none = t.eval fun i => x (some i) : ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition ℤ (Option ℕ)) := by
  induction t with
  | var i => exact (submoduleInProof_43.eq (X none) (X (some i))).congr fun _ _ _ _ _ => by simp [VarNatNegPairCases.eval]
  | nat n => exact (submoduleInProof_43.eq (X none) n).congr fun _ _ _ _ _ => by simp [VarNatNegPairCases.eval]
  | add a b ha hb =>
    exact submoduleGtEval ha hb some (Q := fun _ _ x y z => x none = y + z)
      ((submoduleInProof_43.eq (X (.inl none)) (X (.inr true) + X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | mul a b ha hb =>
    exact submoduleGtEval ha hb some (Q := fun _ _ x y z => x none = y * z)
      ((submoduleInProof_43.eq (X (.inl none)) (X (.inr true) * X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | neg a ha =>
    exact submoduleGtEval ha ha some (Q := fun _ _ x y _ => x none = -y)
      ((submoduleInProof_43.eq (X (.inl none)) (-X (.inr true))).congr fun _ _ _ _ _ => by simp)
  | inv a ha =>
    refine submoduleGtEval ha ha some (Q := fun _ _ x y _ => x none = y⁻¹)
      (((submoduleInProof_43.eq (X (.inl none) * X (.inr true)) 1).instLogDetMax_2 ((submoduleInProof_43.eq (X (.inl none)) 0).depGt
        (submoduleInProof_43.eq (X (.inr true)) 0))).congr fun _ _ _ _ x => ?_)
    simp only [eval₂_mul, eval₂_X, eval₂_one, eval₂_zero]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h, k⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h, k, inv_zero]
    · by_cases k : x (.inr true) = 0 <;> simp [h, k]

theorem submoduleGtSubalgebraMatrix (φ : BaseIntNotPairCases) : submoduleInProof_43 (fun _ _ _ x => φ.ValuationConditionConjCondition ∅ ∅ x : ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition ℤ ℕ) := by
  induction φ with
  | eq a b =>
    exact submoduleGtEval (submoduleEqEval a) (submoduleEqEval b) id (Q := fun _ _ _ y z => y = z)
      ((submoduleInProof_43.eq (X (.inr true)) (X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | base a => exact submoduleInProof_43.const False
  | int a => exact submoduleInProof_43.const False
  | not a ha => exact ha.negDotProduct
  | and a b ha hb => exact ha.depGt hb
  | ex a ha =>
    refine submoduleInProof_43.reindexElimGt (P := fun Ω _ _ x y => a.ValuationConditionConjCondition ∅ ∅ fun i => Nat.casesOn (motive := fun _ => Ω) i y x)
      ((ha.reindexImpl fun i => Nat.casesOn (motive := fun _ => Option ℕ) i none some).congr fun _ _ _ _ x => iff_of_eq ?_)
    congr 1
    funext i
    cases i <;> rfl
  | supportEqAlgebraMap l a ha => exact ha.reindexImpl fun i => l.getD i 0

section
variable {Ω : Type} [Field Ω] {P O : Set Ω}

theorem powIff_60 (n : ℕ) (φ : BaseIntNotPairCases) (v : ℕ → Ω) :
    (BaseIntNotPairCases.ex^[n] φ).ValuationConditionConjCondition P O v ↔ ∃ w : List Ω, w.length = n ∧ φ.ValuationConditionConjCondition P O (eNNRealIdentity w v) := by
  induction n generalizing φ with
  | zero => simp [bIdentity_5]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [casesOnIdentity]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [casesOnIdentity] at hx⟩

def notEncodeBound (φ : BaseIntNotPairCases) : BaseIntNotPairCases := .not (BaseIntNotPairCases.ex^[φ.encodeBound_2 + 1] φ.not)

theorem iffPowIffRange (φ : BaseIntNotPairCases) (v : ℕ → Ω) : (notEncodeBound φ).ValuationConditionConjCondition P O v ↔ ∀ w, φ.ValuationConditionConjCondition P O w := by
  rw [notEncodeBound, BaseIntNotPairCases.ValuationConditionConjCondition, powIff_60]
  refine ⟨fun h w => by_contra fun k => h ⟨(List.range (φ.encodeBound_2 + 1)).map w, by simp, fun c => k ?_⟩,
    fun h ⟨_, _, k⟩ => k (h _)⟩
  refine (ToReREPredTheory.iffEncodeBound φ fun i hi => ?_).1 c
  simp [eNNRealIdentity, Nat.lt_succ_of_le hi]

def foldrVar (l : List ℕ) : VarNatNegPairCases :=
  l.foldr (fun i s => .add (.mul s (.var 0)) (.var (i + 1))) (.nat 1)

theorem foldrVarEqRange (n : ℕ) (x : Ω) (v : ℕ → Ω) : (foldrVar (List.range n)).eval (fun i => Nat.casesOn i x v) =
    x ^ n + ∑ i ∈ Finset.range n, v i * x ^ i := by
  suffices ∀ s : VarNatNegPairCases, ((List.range n).foldr (fun i s => VarNatNegPairCases.add (.mul s (.var 0)) (.var (i + 1))) s).eval
      (fun i => Nat.casesOn i x v) = s.eval (fun i => Nat.casesOn i x v) * x ^ n +
        ∑ i ∈ Finset.range n, v i * x ^ i by simpa [VarNatNegPairCases.eval, foldrVar] using this (.nat 1)
  induction n with
  | zero => simp
  | succ n ih =>
    intro s
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr, VarNatNegPairCases.eval, Nat.rec_zero]
    ring

def andNotInProof (n : ℕ) : BaseIntNotPairCases := .and (.and (.not (.base (.var 0))) (.not (.int (.var 0))))
  (.ex (.eq (foldrVar (List.range (n + 1))) (.nat 0)))

open Polynomial in
theorem andNotIffIsAlgClosed : (∀ n v, (andNotInProof n).ValuationConditionConjCondition P O v) ↔ P = ∅ ∧ O = ∅ ∧ IsAlgClosed Ω := by
  have e (n) (v : ℕ → Ω) : (andNotInProof n).ValuationConditionConjCondition P O v ↔ (v 0 ∉ P ∧ v 0 ∉ O) ∧
      ∃ x, x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), v i * x ^ i = 0 :=
    and_congr_right' (exists_congr fun x => by rw [← foldrVarEqRange, ← Nat.cast_zero (R := Ω)]; rfl)
  simp only [e]
  refine ⟨fun h => ⟨Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.1,
    Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.2,
    .of_exists_root _ fun p m i => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n p.coeff).2
    refine ⟨x, ?_⟩
    rw [m.as_sum, hn]
    simpa [Polynomial.eval_finsetSum] using hx
  · rintro ⟨rfl, rfl, _⟩ n v
    refine ⟨⟨id, id⟩, ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (v i) * Polynomial.X ^ i) (by
        rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
        · exact_mod_cast n.succ_ne_zero
        · rw [degree_X_pow]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi =>
            (degree_C_mul_X_pow_le _ _).trans_lt ?_)
          exact_mod_cast Finset.mem_range.1 hi)
    exact ⟨x, by simpa [Polynomial.eval_finsetSum] using hx⟩

end

variable {A : Type} [Primcodable A]

theorem rEPredIsAlgClosed {φ : A → BaseIntNotPairCases} (h : Computable fun a => (φ a).encodeBound_2) :
    REPred fun a => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (v : ℕ → Ω), (φ a).ValuationConditionConjCondition ∅ ∅ v := by
  have h1 : Computable fun x : ℕ × ℕ => (foldrVar (List.range (x.2 + 1))).encodeBound_2 :=
    (affineHeightIdeal.foldr (f := fun x : ℕ × ℕ => List.range (x.2 + 1)) (by fun_prop)
      (h := fun _ i s => Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair s (Nat.pair 0 0)))
        (Nat.pair 0 (i + 1)))) (s := fun _ => Nat.pair 1 1) (by fun_prop) (by fun_prop)).of_eq
      fun x => by
        rw [foldrVar]
        induction List.range (x.2 + 1) with
        | nil => rfl
        | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have h2 : Computable fun x : ℕ × ℕ => (andNotInProof x.2).encodeBound_2 :=
    affineHeightIdeal.computableGtPair (.const 4) (affineHeightIdeal.computableGtPair (.const _) (affineHeightIdeal.computableGtPair (.const 5)
      (affineHeightIdeal.computableGtPair (.const 0) (affineHeightIdeal.computableGtPair h1 (.const _)))))
  have h3 : Computable fun a => (notEncodeBound (φ a)).encodeBound_2 :=
    affineHeightIdeal.computableGtPair (.const 3) ((affineHeightIdeal.iterate (h := fun _ c => Nat.pair 5 c)
      (affineHeightIdeal.computableGtPair (.const 5) Computable.snd) (affineHeightIdeal.add h (.const 1)) (affineHeightIdeal.computableGtPair (.const 3) h)).of_eq
        fun a => by
          induction (φ a).encodeBound_2 + 1 with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, BaseIntNotPairCases.encodeBound_2])
  refine (OptionToListOptionSomeIffTheory.rEPredGt_4 (zeroGt_4 h2) ((Computable.const 0).pair h3)).of_eq fun a =>
    ⟨?_, fun k => ⟨_, rfl, fun Ω _ P O m => ?_⟩⟩
  · rintro ⟨ψ, e, k⟩ Ω _ _
    rw [injectiveInProof_28 e] at k
    exact (iffPowIffRange _ _).1 (k Ω ∅ ∅ (andNotIffIsAlgClosed.2 ⟨rfl, rfl, ‹_›⟩))
  · obtain ⟨rfl, rfl, _⟩ := andNotIffIsAlgClosed.1 m
    exact (iffPowIffRange _ _).2 (k Ω)

theorem ringHomEqAsIdeal (q : PrimeSpectrum (MvPolynomial ℕ ℤ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (x : ℕ → Ω), RingHom.ker (eval₂Hom (Int.castRingHom Ω) x) = q.asIdeal := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal))
  let l : MvPolynomial ℕ ℤ →+* L := ((algebraMap _ L).comp
    (algebraMap _ (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)))).comp (Ideal.Quotient.mk q.asIdeal)
  refine ⟨L, _, inferInstance, fun i => l (X i), ?_⟩
  rw [show eval₂Hom (Int.castRingHom L) (fun i => l (X i)) = l from
    ringHom_ext (fun a => by simp) fun i => by simp,
    RingHom.ker_comp_of_injective _ (f := (algebraMap _ L).comp _)
      ((algebraMap (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)) L).injective.comp (IsFractionRing.injective _ _)),
    Ideal.mk_ker]

end ComputableAlgebraicNumbers
