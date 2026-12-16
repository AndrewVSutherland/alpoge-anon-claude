module

public import P.EffectiveFunctionFields.PrimitiveElementModels.PolynomialMvPolynomialCondition
public import P.EffectiveFunctionFields.PrimitiveElementModels.HpqPrim
public import P.EffectiveFunctionFields.PrimitiveElementModels.MetricStrictBound
public import P.EffectiveFunctionFields.PrimitiveElementModels.AlgOfSizeOfDigitsFin
public import P.EffectiveFunctionFields.PrimitiveElementModels.GenSubalgebraCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2.ValuationConditionArithmetic_3

open MvPolynomial Arithmetic.V.EffectiveForm Fintype Arithmetic.EffectiveAlgebra MinimalPrimTheory

section Gauss
variable {σ : Type}

theorem coeffDivisibility_3 (n : ℕ) : ∀ (q b d : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ),
    map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b → map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c →
    0 < n → (∀ k, 0 < k → k < n → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c) → ∀ m, (n : ℤ) ∣ q.coeff m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q b d c hqc hd hn hminImpl m
  by_cases h1 : n = 1
  · subst h1; simp
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac with optionEquivLeftInProof_9
  have hHnIdentity : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, mul_zero] at hn'; omega
    · exact h
  have hHnIdentity_3 : n' < n := by rw [hn']; nlinarith [hp.two_le]
  haveI := Fact.mk hp
  have hinj : Function.Injective (map (algebraMap ℤ ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :=
    MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have hNatDegreeStrictBound : q * d = (n : MvPolynomial σ ℤ) * b := hinj (by
    rw [map_mul, map_mul, hd, map_natCast, ← hqc]; ring)
  have hφ : ∀ r' : ℤ, Int.castRingHom (ZMod p) r' = 0 ↔ (p : ℤ) ∣ r' := fun r' => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r' p
  have hprodImpl : map (Int.castRingHom (ZMod p)) q * map (Int.castRingHom (ZMod p)) d = 0 := by
    have hp0 : ((p : MvPolynomial σ (ZMod p))) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)), ZMod.natCast_self, map_zero]
    rw [← map_mul, hNatDegreeStrictBound, map_mul, map_natCast, hn', Nat.cast_mul, hp0, zero_mul, zero_mul]
  have hPowLeJ_6 : map (algebraMap ℤ ℚ) (C (p : ℤ) : MvPolynomial σ ℤ) = (p : MvPolynomial σ ℚ) := by simp
  rcases mul_eq_zero.mp hprodImpl with hq0Impl | hd0Impl
  · obtain ⟨q', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ q).mpr hq0Impl
    have hc' : map (algebraMap ℤ ℚ) q' * ((p : MvPolynomial σ ℚ) * c) = map (algebraMap ℤ ℚ) b := by
      rw [← hqc, map_mul, hPowLeJ_6]; ring
    have hd' : map (algebraMap ℤ ℚ) d = (n' : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      rw [hd, hn', Nat.cast_mul]; ring
    have hminImpl_2 : ∀ k, 0 < k → k < n' → ∀ d' : MvPolynomial σ ℤ,
        map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      intro k hk hknImpl d' h
      exact hminImpl (k * p) (Nat.mul_pos hk hp.pos) (by rw [hn']; nlinarith [hp.pos]) d'
        (by rw [h, Nat.cast_mul]; ring)
    have := ih n' hHnIdentity_3 q' b d _ hc' hd' hHnIdentity hminImpl_2 m
    rw [coeff_C_mul, hn', Nat.cast_mul]
    exact mul_dvd_mul_left _ this
  · obtain ⟨d', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ d).mpr hd0Impl
    refine absurd ?_ (hminImpl n' hHnIdentity hHnIdentity_3 d')
    have hp0 : (p : MvPolynomial σ ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [← hPowLeJ_6, ← map_mul, hd, hn', Nat.cast_mul, hPowLeJ_6]; ring

theorem coeffEqMvPolynomial_5 (q b : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ)
    (h : map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b) {m : σ →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (q.coeff m).natAbs ∧
      ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c := by
    obtain ⟨N, hN, d, hd⟩ := nNeMvPolynomial c
    exact ⟨N, Nat.pos_of_ne_zero hN, d, hd⟩
  obtain ⟨hn, d, hd⟩ := Nat.find_spec hex
  have hminImpl : ∀ k, 0 < k → k < Nat.find hex → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c :=
    fun k hk hknImpl d' h' => Nat.find_min hex hknImpl ⟨hk, d', h'⟩
  have hdvd := coeffDivisibility_3 (Nat.find hex) q b d c h hd hn hminImpl m
  refine ⟨Nat.find hex, hn, Nat.le_of_dvd (Int.natAbs_pos.mpr hm) ?_, d, hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd

end Gauss

section PairFilterLogUpdateCommData
variable {σ τ : Type}

theorem boundedDegreeRename {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 h f

theorem renameToRingHom_2 {g : ℕ} (f : σ → τ) {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition g q) :
    NatDegreeBoundedDegreeCondition g (q.map (rename f).toRingHom) :=
  ⟨(Polynomial.natDegree_map_le).trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact boundedDegreeRename f (h.2 k)⟩

end PairFilterLogUpdateCommData

private theorem isIntegralInProof_66 {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem isIntegralAdjoin_23 {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) {x : K}
    (h : IsIntegral (subalgebraInProof_16 u) x) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x :=
  isIntegralInProof_66 _ _ (fun z hz => by
    have hle : subalgebraInProof_16 u ≤ (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hz) h

section Model
variable (E : FieldCharZeroCharZeroQuotData)

def cardInProof_68 : Fin (card E.τ) → E.K := E.y ∘ (equivFin E.τ).symm

def mvPolynomialCard_7 : MvPolynomial E.τ ℤ →+* MvPolynomial (Fin (card E.τ)) ℤ := (rename (equivFin E.τ)).toRingHom

def mvPolynomialCard_12 : MvPolynomial (Fin (card E.τ)) ℤ →+* MvPolynomial E.τ ℤ := (rename (equivFin E.τ).symm).toRingHom

variable {E}

theorem aevalIdentity_336 (p : MvPolynomial E.τ ℤ) : aeval (cardInProof_68 E) (mvPolynomialCard_7 E p) = aeval E.y p := by
  have h : cardInProof_68 E ∘ equivFin E.τ = E.y := by funext i; simp [cardInProof_68]
  simp only [mvPolynomialCard_7, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h]

theorem aevalIdentity_335 (p : MvPolynomial (Fin (card E.τ)) ℤ) : aeval E.y (mvPolynomialCard_12 E p) = aeval (cardInProof_68 E) p := by
  simp only [mvPolynomialCard_12, cardInProof_68, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

theorem evalIdentity_193 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) (v : E.K) :
    (q.map (mvPolynomialCard_12 E)).eval₂ (aeval E.y).toRingHom v = q.eval₂ (aeval (cardInProof_68 E)).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aevalIdentity_335 p

theorem evalIdentity_437 (q : Polynomial (MvPolynomial E.τ ℤ)) (v : E.K) :
    (q.map (mvPolynomialCard_7 E)).eval₂ (aeval (cardInProof_68 E)).toRingHom v = q.eval₂ (aeval E.y).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aevalIdentity_336 p

theorem pIdentity_33 (p : MvPolynomial E.τ ℤ) : mvPolynomialCard_12 E (mvPolynomialCard_7 E p) = p := by
  simp [mvPolynomialCard_12, mvPolynomialCard_7, rename_rename]

theorem pIdentity_65 (p : MvPolynomial (Fin (card E.τ)) ℤ) : mvPolynomialCard_7 E (mvPolynomialCard_12 E p) = p := by
  simp [mvPolynomialCard_12, mvPolynomialCard_7, rename_rename]

theorem qIdentity_46 (q : Polynomial (MvPolynomial E.τ ℤ)) : (q.map (mvPolynomialCard_7 E)).map (mvPolynomialCard_12 E) = q := by
  rw [Polynomial.map_map, show (mvPolynomialCard_12 E).comp (mvPolynomialCard_7 E) = RingHom.id _ from RingHom.ext pIdentity_33,
    Polynomial.map_id]

theorem qIdentity_31 (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    (q.map (mvPolynomialCard_12 E)).map (mvPolynomialCard_7 E) = q := by
  rw [Polynomial.map_map, show (mvPolynomialCard_7 E).comp (mvPolynomialCard_12 E) = RingHom.id _ from RingHom.ext pIdentity_65,
    Polynomial.map_id]

theorem evalIff_32 {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K}
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)
    (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    q.eval₂ (aeval (cardInProof_68 E)).toRingHom Y = 0 ↔ F.map (mvPolynomialCard_7 E) ∣ q := by
  rw [← evalIdentity_193, hF]
  constructor
  · intro h
    have := Polynomial.map_dvd (mvPolynomialCard_7 E) h
    rwa [qIdentity_31] at this
  · intro h
    have := Polynomial.map_dvd (mvPolynomialCard_12 E) h
    rwa [qIdentity_46] at this

def cardMvPolynomial_6 (E : FieldCharZeroCharZeroQuotData) : Fin (card E.τ) → MvPolynomial (Option E.τ) ℤ :=
  fun k => X (some ((equivFin E.τ).symm k))

theorem aevalEqEval_40 (Y : E.K) (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ))
    (v : MvPolynomial (Option E.τ) ℤ) :
    aeval (fun o : Option E.τ => o.elim Y E.y) (q.eval₂ (aeval (cardMvPolynomial_6 E)).toRingHom v) =
      q.eval₂ (aeval (cardInProof_68 E)).toRingHom (aeval (fun o : Option E.τ => o.elim Y E.y) v) := by
  have h := Polynomial.hom_eval₂ q (aeval (R := ℤ) (cardMvPolynomial_6 E)).toRingHom
    (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom v
  have hc : (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom.comp
      (aeval (R := ℤ) (cardMvPolynomial_6 E)).toRingHom = (aeval (R := ℤ) (cardInProof_68 E)).toRingHom := by
    have h2 := MvPolynomial.comp_aeval (R := ℤ) (f := cardMvPolynomial_6 E)
      (φ := aeval (R := ℤ) fun o : Option E.τ => o.elim Y E.y)
    have h3 : (fun i => aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y) (cardMvPolynomial_6 E i)) = cardInProof_68 E := by
      funext i; simp [cardMvPolynomial_6, cardInProof_68]
    rw [h3] at h2
    exact congrArg AlgHom.toRingHom h2
  rw [hc] at h
  exact h

end Model


section Model
variable {E : FieldCharZeroCharZeroQuotData}

theorem polynomialMvPolynomial_37 (i : Fin (card E.τ)) :
    NatDegreeBoundedDegreeCondition 1 (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using (boundedDegree_2 (Fin (card E.τ)) (Fin (card E.τ)) 1 1 (X i : MvPolynomial (Fin (card E.τ)) ℤ) 0).2.2.2.2.1 (boundedDegreeMvPolynomial i)
  · simpa using boundedDegreeMvPolynomial_4 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using boundedDegreeMvPolynomial_3 (σ := Fin (card E.τ)) 1

theorem polynomialMvPolynomial_86 : NatDegreeBoundedDegreeCondition 1 (Polynomial.X : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using boundedDegreeMvPolynomial_3 (σ := Fin (card E.τ)) 1
  · simpa using boundedDegreeMvPolynomial_4 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X] using boundedDegreeMvPolynomial_3 (σ := Fin (card E.τ)) 1

theorem polynomialMvPolynomial_83 (i : Fin (card E.τ)) :
    NatDegreeBoundedDegreeCondition 1 (Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨by simp, fun k => ?_⟩
  rcases k with _ | k
  · simpa using boundedDegreeMvPolynomial i
  · simpa [Polynomial.coeff_C] using boundedDegreeMvPolynomial_3 (σ := Fin (card E.τ)) 1

def modelElim (s : ℕ) (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (hτ : card E.τ ≤ s) (monicInProof_34 : F.Monic)
    (modelInProof_49 : NatDegreeBoundedDegreeCondition s F)
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) :
    ModelInProof (s + 1) (fun o : Option E.τ => o.elim Y E.y) where
  dim := card E.τ
  base := cardMvPolynomial_6 E
  prim := X none
  lead := 1
  eqn o := o.elim (F.map (mvPolynomialCard_7 E)) fun j => Polynomial.X - Polynomial.C (X (equivFin E.τ j))
  minimal := F.map (mvPolynomialCard_7 E)
  den := 1
  num o := o.elim Polynomial.X fun j => Polynomial.C (X (equivFin E.τ j))
  size := by
    have hF' : NatDegreeBoundedDegreeCondition (s + 1) (F.map (mvPolynomialCard_7 E)) :=
      boundedDegree_35 (Nat.le_succ s) (renameToRingHom_2 _ modelInProof_49)
    have h1 : 1 ≤ s + 1 := by omega
    refine ⟨by omega, h1, fun k => boundedDegree_8 h1 (boundedDegreeMvPolynomial _),
      boundedDegree_8 h1 (boundedDegreeMvPolynomial _), fun o => ?_, hF', boundedDegree_8 h1 ?_⟩
    · cases o with
      | none => exact ⟨hF', boundedDegree_35 h1 polynomialMvPolynomial_86⟩
      | some j => exact ⟨boundedDegree_35 h1 (polynomialMvPolynomial_37 _), boundedDegree_35 h1 (polynomialMvPolynomial_83 _)⟩
    · simpa using boundedDegreeMvPolynomial_4 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  indep := by
    have h := E.indep.comp _ (equivFin E.τ).symm.injective
    convert h using 1
    funext k; simp [cardMvPolynomial_6]
  hLeadPos := Nat.one_pos
  eqnMonic_2 o := by
    cases o with
    | none => exact monicInProof_34.map _
    | some j => exact Polynomial.monic_X_sub_C _
  hEqnMembership o := by
    rw [evalEqZero_4, RingHom.mem_ker]
    erw [aevalEqEval_40]
    cases o with
    | none =>
      simp only [Option.elim, one_smul, aeval_X]
      rw [evalIdentity_437]
      exact (hF F).mpr dvd_rfl
    | some j => simp [cardInProof_68]
  minimalMonic := monicInProof_34.map _
  polynomialMvPolynomial_33 q := by
    rw [evalEqZero_4, RingHom.mem_ker]
    erw [aevalEqEval_40]
    simp only [aeval_X, Option.elim]
    exact evalIff_32 hF q
  den_ne_zero := one_ne_zero
  den_mul o := by
    cases o <;> simp [cardMvPolynomial_6]

end Model


section Model
variable {E : FieldCharZeroCharZeroQuotData} {s : ℕ} {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K} (hτ : card E.τ ≤ s) (monicInProof_34 : F.Monic)
  (modelInProof_49 : NatDegreeBoundedDegreeCondition s F)
  (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)

theorem modelElimEqCard : (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).ofDigitsFin = cardInProof_68 E := by
  funext k; simp [ModelInProof.ofDigitsFin, modelElim, cardMvPolynomial_6, cardInProof_68] <;> rfl

theorem modelElimEqY : (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).aevalPrim = Y := by
  simp [ModelInProof.aevalPrim, modelElim]

theorem modelElimEqResultant :
    (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).metricStrictBound = mvPolynomialCard_7 E (F.resultant F.derivative F.natDegree (F.natDegree - 1)) := by
  show (F.map (mvPolynomialCard_7 E)).resultant (F.map (mvPolynomialCard_7 E)).derivative (F.map (mvPolynomialCard_7 E)).natDegree
    ((F.map (mvPolynomialCard_7 E)).natDegree - 1) = _
  rw [Polynomial.derivative_map, monicInProof_34.natDegree_map, Polynomial.resultant_map_map]

end Model

section EtaleCoordinates_2
variable {E : FieldCharZeroCharZeroQuotData} {ι : Type} {w : ι → E.K} {g : ℕ} (M : ModelInProof g w)

attribute [local instance] ModelInProof.mvPolynomialDim ModelInProof.fractionRingMvPolynomial_3

theorem mvPolynomialEqAeval_26 (z : gen w) (hz : IsIntegral (subalgebraInProof_16 M.ofDigitsFin) (z : E.K)) :
    ∃ c : Fin M.minimal.natDegree → MvPolynomial (Fin M.dim) ℚ,
      aeval M.ofDigitsFin (map (algebraMap ℤ ℚ) M.metricStrictBound) * z = ∑ j, aeval M.ofDigitsFin (c j) * M.aevalPrim ^ (j : ℕ) := by
  have h : map (algebraMap ℤ ℚ) M.metricStrictBound • z ∈ Subalgebra.toSubmodule M.order :=
    M.algebraMapMemOrder (M.isIntegralMvPolynomial_2 hz)
  rw [M.subalgebraEqSubmodule] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  have hd := M.dimEqMinimal
  refine ⟨fun j => c (Fin.cast hd.symm j), ?_⟩
  have hc' := congrArg (fun v : gen w => (v : E.K)) hc
  simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, M.algebraMapEqAeval_6,
    PowerBasis.coe_basis, M.genIdentity_13, IntermediateField.coe_pow, M.genEqAevalPrim] at hc'
  rw [← hc']
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

end EtaleCoordinates_2

section modelInProof_53
variable {σ : Type}

theorem aevalGtElim {K : Type} [Field K] [CharZero K] (u : σ → K) (p : MvPolynomial σ ℚ) : aeval u p ∈ gen u :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)

theorem aevalIdentity_412 {K : Type} [Field K] [CharZero K] (u : σ → K) {d : MvPolynomial σ ℤ}
    {c : MvPolynomial σ ℚ} {N : ℕ} (h : map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c) :
    aeval u d = N * aeval u c := by
  rw [← aeval_map_algebraMap ℚ, h, map_mul, map_natCast]

theorem polynomialInProof_70 {g m : ℕ} (D : Fin m → MvPolynomial σ ℤ) (hD : ∀ j, Bounded g (D j))
    (hm : m ≤ g) : NatDegreeBoundedDegreeCondition g (∑ j, Polynomial.C (D j) * Polynomial.X ^ (j : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega), fun k => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.symm))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    exact hD _
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h' => hk (by rw [h']; exact b.2)]
    exact boundedDegreeMvPolynomial_3 g

theorem scaleRootsInProof {g g' : ℕ} (W : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) (hW : NatDegreeBoundedDegreeCondition g W)
    (hn : ∀ k ≤ W.natDegree, n ^ k ≤ 2 ^ g') : NatDegreeBoundedDegreeCondition (g + g') (W.scaleRoots (C (n : ℤ))) := by
  refine ⟨(Polynomial.natDegree_scaleRoots W _).le.trans (hW.1.trans (Nat.le_add_right g g')), fun k => ?_⟩
  rw [Polynomial.coeff_scaleRoots, ← map_pow]
  exact boundedDegree_3 (hW.2 k) (boundedDegreeMvPolynomial_4 _ (by rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hn _ (Nat.sub_le _ _)))

end modelInProof_53

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2.ValuationConditionArithmetic_3
