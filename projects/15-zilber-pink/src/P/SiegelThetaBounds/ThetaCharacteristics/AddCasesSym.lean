import P.MumfordTateHeights.EffectiveLieBounds.ComapSubmodule

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8 OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity EvenAevalIdentityValuationData matrixInProof_49 SubgroupCondition)
variable {g r : ℕ}

section placeDistinct
variable {M : ℕ} {c₀ : toLexInProof g M} {T : Pt (g + r)}
abbrev subringMatrix_9 (c₀ : toLexInProof g M) (T : Pt (g + r)) (c : elimAddCases g r M) : ℂ := F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c
lemma subringMatrix_6 (H : MatrixCoreConditionCondition) {L : ℕ} (hLNonneg : L ≠ 0) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) :
    subringInProof_5 (2 * L) (matrixInProof_49 (2 * L)) (mulNotMemNonunits L c₀ T) ∧ rootsInProof (2 * L) (mulNotMemNonunits L c₀ T) := by
  have S := H g r (2 * L) (by omega) T hT
  rw [show ((2 * L : ℕ) : ℤ) = 2 * L by push_cast; rfl] at S
  have e : mulNotMemNonunits L c₀ T = fun a => (OptimalSubvarieties.co M T (none, c₀))⁻¹ * linearIndependentEqInl T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    ext a; rw [mulNotMemNonunits, div_eq_inv_mul]; congr 2; ext i; push_cast; ring
  rw [e]
  exact ⟨(subringTotalDegree S).smul _, fun a => (S.nz a).imp fun m hm => mul_ne_zero (inv_ne_zero h0) hm⟩
lemma mulIdentity_1133 {k : ℕ} (mvPolynomialInProof : k ≠ 0) (L : ℕ) (y : LtImpl (g + r)) : mulNotMemNonunits (k * L) c₀ T ((k : ℤ) • y) = mulNotMemNonunits L c₀ T y := by
  rw [mulNotMemNonunits, mulNotMemNonunits]; congr 2; ext i
  have : (k : ℚ) ≠ 0 := by exact_mod_cast mvPolynomialInProof
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]
lemma sigmaIdentity_2 {k L : ℕ} (hM : M = 4 * k) (hLNonneg : L ≠ 0) (o : Ox r) (c : toLexInProof g M) (mvPolynomialInProof : k ≠ 0) :
    mulNotMemNonunits (k * L) c₀ T ((L : ℤ) • inrGtEqMatrix (fun i => ((c i : ℕ) : ℤ)) + (4 * (k * L) : ℤ) • -vAddRingChar g (evalIff_4 o)) = subringMatrix_9 c₀ T (o, c) := by
  rw [mulNotMemNonunits, subringMatrix_9, F.totalDegreeEqAeval]; congr 1
  rw [OptimalSubvarieties.co]; congr 1; ext i
  have h1 : (L : ℚ) ≠ 0 := by exact_mod_cast hLNonneg
  have h2 : (k : ℚ) ≠ 0 := by exact_mod_cast mvPolynomialInProof
  have h3 : (M : ℚ) = 4 * k := by exact_mod_cast hM
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, inrGtEqMatrix, vAddRingChar, Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | j | j
  · simp [e3Impl, h3]; field_simp
  · simp [e3Impl, h3]; field_simp
  · simp [e3Impl]
  · rcases o with _ | p
    · simp [e3Impl, evalIff_4]
    · by_cases c : j = p.1.1 ∨ j = p.1.2
      · simp [e3Impl, evalIff_4, c]; field_simp
      · simp [e3Impl, evalIff_4, c]
lemma nNeEvalIff_2 (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (hLNonneg : L ≠ 0)
    (mvPolynomialInProof : k ≠ 0) (o : Ox r) (c : LtImpl g) : ∃ (c' : toLexInProof g M) (n : ℕ), n ≠ 0 ∧
      mulNotMemNonunits (k * L) c₀ T ((L : ℤ) • inrGtEqMatrix c + (4 * (k * L) : ℤ) • -vAddRingChar g (evalIff_4 o)) ^ n = subringMatrix_9 c₀ T (o, c') ^ n := by
  have S := (subringMatrix_6 H (mul_ne_zero mvPolynomialInProof hLNonneg) hT h0).1
  have M0 : (0 : ℤ) < M := by omega
  let c' : toLexInProof g M := fun i => ⟨(c i % M).toNat, by
    have := Int.emod_lt_of_pos (c i) M0
    have := Int.emod_nonneg (c i) M0.ne'
    omega⟩
  have e : c = (fun i => ((c' i : ℕ) : ℤ)) + (4 * k : ℤ) • fun i => c i / M := by
    ext i
    simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg (c i) M0.ne')]
    rw [show (4 * k : ℤ) = M by omega, Int.emod_add_mul_ediv]
  refine ⟨c', 8 * (2 * ((k * L : ℕ) : ℤ)).natAbs ^ 2, ?_, ?_⟩
  · have : 0 < (2 * ((k * L : ℕ) : ℤ)).natAbs := by have := mul_ne_zero mvPolynomialInProof hLNonneg; omega
    positivity
  · have : (L : ℤ) • inrGtEqMatrix c + (4 * (k * L) : ℤ) • -vAddRingChar g (evalIff_4 o) = (L : ℤ) • inrGtEqMatrix (fun i => ((c' i : ℕ) : ℤ)) +
        (4 * (k * L) : ℤ) • -vAddRingChar g (evalIff_4 o) + (2 * (2 * ((k * L : ℕ) : ℤ))) • inrGtEqMatrix fun i => c i / M := by
      conv_lhs => rw [e]
      push_cast; (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
    rw [this, S.mapsToIdentity, mul_pow, natAbsEqOne S.pure, one_mul, sigmaIdentity_2 hM hLNonneg o c' mvPolynomialInProof]
lemma nNeEvalIff (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (hLNonneg : L ≠ 0)
    (mvPolynomialInProof : k ≠ 0) (o : Ox r) (c : LtImpl g) : ∃ (c' : toLexInProof g M) (n : ℕ), n ≠ 0 ∧
      mulNotMemNonunits L c₀ T ((L : ℤ) • inrGtEqMatrix c + (L : ℤ) • (4 : ℤ) • -vAddRingChar g (evalIff_4 o)) ^ n = subringMatrix_9 c₀ T (o, c') ^ n := by
  have := nNeEvalIff_2 H hT h0 hM hLNonneg mvPolynomialInProof o ((k : ℤ) • c)
  rwa [show (L : ℤ) • inrGtEqMatrix ((k : ℤ) • c) + (4 * (k * L) : ℤ) • -vAddRingChar g (evalIff_4 o) =
    (k : ℤ) • ((L : ℤ) • inrGtEqMatrix c + (L : ℤ) • (4 : ℤ) • -vAddRingChar g (evalIff_4 o)) by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module, mulIdentity_1133 mvPolynomialInProof] at this
lemma evalIffEqZero_3 : vAddRingChar g (evalIff_4 (none : Ox r)) = 0 := aEqB_11 (by simp) (by simp) (by rw [wIdentity_11, map_zero]; rfl)
lemma powLeftInjZeroLeEq {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F} {n : ℕ}
    (n0 : n ≠ 0) (e : a ^ n = b ^ n) : v a = v b :=
  (pow_left_inj₀ zero_le' zero_le' n0).1 (by rw [← map_pow, ← map_pow, e])

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
def subgroupInProof_52 (c₀ : toLexInProof g M) (T : Pt (g + r)) : Prop := ∀ L : ℕ, L ≠ 0 → SiegelModularVarieties.GaloisOrbitLemmas.ValuationCondition v L fun a => mulNotMemNonunits L c₀ T (inrGtEqMatrix a)
lemma subringMatrixIdentity (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (hLNonneg : L ≠ 0)
    (mvPolynomialInProof : k ≠ 0) (c : LtImpl g) : ∃ c', v (mulNotMemNonunits L c₀ T (inrGtEqMatrix ((L : ℤ) • c))) = v (subringMatrix_9 c₀ T (none, c')) := by
  obtain ⟨c', n, n0, e⟩ := nNeEvalIff H hT h0 hM hLNonneg mvPolynomialInProof none c
  rw [evalIffEqZero_3, neg_zero, smul_zero, smul_zero, add_zero, ← mapSmulElim] at e
  exact ⟨c', powLeftInjZeroLeEq v n0 e⟩
lemma subgroupInProof_68 (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (mvPolynomialInProof : k ≠ 0)
    (h1 : ∀ c, v (subringMatrix_9 c₀ T (none, c)) ≤ 1) (h2 : ∀ a, ∃ c, SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubringCondition a c ∧ v (subringMatrix_9 c₀ T (none, c)) = 1) :
    subgroupInProof_52 v c₀ T := fun L hLNonneg a => by
  refine ⟨by obtain ⟨c', e⟩ := subringMatrixIdentity v H hT h0 hM hLNonneg mvPolynomialInProof a; exact e.trans_le (h1 c'), ?_⟩
  obtain ⟨c, hc, e⟩ := h2 a
  choose m hm using hc
  refine ⟨m, ?_⟩
  have : (fun i => ((c i : ℕ) : ℤ)) = (k : ℤ) • (a + (2 : ℤ) • m) := by
    ext i
    have := hm i
    rw [show (M : ℤ) = 4 * k by omega] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine Eq.trans ?_ e
  beta_reduce
  rw [← sigmaIdentity_2 hM hLNonneg none c mvPolynomialInProof, this, evalIffEqZero_3, ← mulIdentity_1133 mvPolynomialInProof L]
  congr 2; (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
lemma oneIdentity_116 (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) (h2 : v 2 = 1) (G : subgroupInProof_52 v c₀ T) {L : ℕ}
    (hLNonneg : L ≠ 0) {ψ : LtImpl (g + r) → Γ} (t : matrixInProof_24 (2 * L) (fun a => v (mulNotMemNonunits L c₀ T a)) ψ) (a : LtImpl g) : ψ (inrGtEqMatrix a) = 1 := by
  obtain ⟨S, N⟩ := subringMatrix_6 H hLNonneg hT h0
  have k := valuationCondition_2 v S.pure N.appIdentity_4 (by omega) h2 (G L hLNonneg)
  obtain ⟨m, hm⟩ := t.ex (inrGtEqMatrix a)
  obtain ⟨m', hm'⟩ := (k a).2
  refine le_antisymm ?_ (hm'.symm.le.trans (t.le1Impl (inrGtEqMatrix a) (inrGtEqMatrix (a + (2 * L : ℤ) • m')) m' (by rw [inrGtIdentity, mapSmulElim])))
  rw [← hm, ← mapSmulElim, ← inrGtIdentity]; exact (k _).1
lemma evalIffEqSubringMatrix (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (mvPolynomialInProof : k ≠ 0)
    (h2 : v 2 = 1) (G : subgroupInProof_52 v c₀ T) {L : ℕ} (hLNonneg : L ≠ 0) {ψ : LtImpl (g + r) → Γ}
    (t : matrixInProof_24 (2 * L) (fun a => v (mulNotMemNonunits L c₀ T a)) ψ) (o : Ox r) (c : toLexInProof g M)
    (hc : ∀ c', v (subringMatrix_9 c₀ T (o, c')) ≤ v (subringMatrix_9 c₀ T (o, c))) :
    ψ ((4 : ℤ) • vAddRingChar g (evalIff_4 o)) ^ L ^ 2 = v (subringMatrix_9 c₀ T (o, c)) := by
  have realInProof_67 := mul_ne_zero mvPolynomialInProof hLNonneg
  obtain ⟨S, N⟩ := subringMatrix_6 H realInProof_67 hT h0
  obtain ⟨ψ', t'⟩ := S.matrixGtEval v N (by omega) h2
  rw [← t.pow (by omega) (oneIdentity_116 v H hT h0 h2 G hLNonneg t), ← t.existsCharZeroIsAlgClosed]
  apply le_antisymm
  · obtain ⟨m, hm⟩ := t.ex (-((L : ℤ) • (4 : ℤ) • vAddRingChar g (evalIff_4 o)))
    obtain ⟨c', n, n0, e⟩ := nNeEvalIff H hT h0 hM hLNonneg mvPolynomialInProof o ((2 : ℤ) • m)
    rw [← hm]
    refine le_trans (le_of_eq ?_) ((powLeftInjZeroLeEq v n0 e).trans_le (hc c'))
    congr 2; (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
  · rw [← sigmaIdentity_2 hM hLNonneg o c mvPolynomialInProof]
    refine (t'.le1Impl ((4 * (k * L) : ℤ) • -vAddRingChar g (evalIff_4 o) + inrGtEqMatrix ((L : ℤ) • fun i => ((c i : ℕ) : ℤ))) _ 0 (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)).trans ?_
    rw [t'.shift (by omega) (oneIdentity_116 v H hT h0 h2 G realInProof_67 t')]
    obtain ⟨m, hm⟩ := t'.ex ((4 * (k * L) : ℤ) • -vAddRingChar g (evalIff_4 o))
    rw [← hm]
    refine le_trans (le_of_eq ?_) (t.le _ m)
    beta_reduce
    rw [← mulIdentity_1133 mvPolynomialInProof L]
    congr 2; push_cast; module
lemma addEqOne_31 (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (mvPolynomialInProof : k ≠ 0)
    (h2 : v 2 = 1) (G : subgroupInProof_52 v c₀ T) (h1 : ∀ o c, (∀ c', v (subringMatrix_9 c₀ T (o, c')) ≤ v (subringMatrix_9 c₀ T (o, c))) →
      v (subringMatrix_9 c₀ T (o, c)) ≠ 0 → v (subringMatrix_9 c₀ T (o, c)) = 1) {L : ℕ} (hLNonneg : L ≠ 0) (a : LtImpl (g + r)) :
    v (mulNotMemNonunits L c₀ T a) ≤ 1 ∧ ∃ m, v (mulNotMemNonunits L c₀ T (a + (2 * L : ℤ) • inrGtEqMatrix m)) = 1 := by
  obtain ⟨S, N⟩ := subringMatrix_6 H hLNonneg hT h0
  obtain ⟨ψ, t⟩ := S.matrixGtEval v N (by omega) h2
  have p := oneIdentity_116 v H hT h0 h2 G hLNonneg t
  have := t.all (by omega) p (fun o => by
    have : Nonempty (toLexInProof g M) := ⟨c₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (subringMatrix_9 c₀ T (o, c))
    have e := evalIffEqSubringMatrix v H hT h0 hM mvPolynomialInProof h2 G hLNonneg t o c hc
    rw [h1 o c hc (e ▸ pow_ne_zero _ (t.ne _)), show (4 : ℤ) = (4 : ℕ) from rfl, t.pow (by omega) p, ← pow_mul] at e
    exact (pow_eq_one_iff_of_nonneg zero_le' (by positivity)).1 e) a
  exact ⟨this ▸ t.le1Impl a a 0 (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module), this ▸ t.ex a⟩
lemma isAlgebraicInProof_50 (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (mvPolynomialInProof : k ≠ 0)
    (ha : ∀ c, IsAlgebraic ℚ (subringMatrix_9 c₀ T c)) {L : ℕ} (hLNonneg : L ≠ 0) (a : LtImpl (g + r)) : IsAlgebraic ℚ (mulNotMemNonunits L c₀ T a) := by
  have : IsIntegral (algebraicClosure ℚ ℂ) (mulNotMemNonunits L c₀ T a) :=
    (IntegralClosureBounds.isIntegralIffPolynomial (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO => by
      have le : ∀ x, IsAlgebraic ℚ x → O.valuation x ≤ 1 := fun x hx =>
        (O.valuation_le_one_iff x).2 (hO ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      have one : ∀ x, IsAlgebraic ℚ x → O.valuation x ≠ 0 → O.valuation x = 1 := fun x hx x0 =>
        le_antisymm (le x hx) ((inv_le_one₀ (zero_lt_iff.2 x0)).1 (map_inv₀ O.valuation x ▸ le _ hx.inv))
      refine (O.valuation_le_one_iff _).1 (addEqOne_31 O.valuation H hT h0 hM mvPolynomialInProof (one 2 (isAlgebraic_nat 2) (by simp))
        (fun L hLNonneg c => ⟨?_, ?_⟩) (fun o c _ => one _ (ha _)) hLNonneg a).1
      · obtain ⟨c', e⟩ := subringMatrixIdentity O.valuation H hT h0 hM hLNonneg mvPolynomialInProof c
        exact e.trans_le (le _ (ha _))
      · obtain ⟨m, hm⟩ := (subringMatrix_6 H hLNonneg hT h0).2.appIdentity_4 ((L : ℤ) • c)
        obtain ⟨c', e⟩ := subringMatrixIdentity O.valuation H hT h0 hM hLNonneg mvPolynomialInProof (c + (2 : ℤ) • m)
        rw [show (L : ℤ) • (c + (2 : ℤ) • m) = (L : ℤ) • c + (2 * L : ℤ) • m by module] at e
        exact ⟨m, e.trans (one _ (ha _) (by rw [← e]; exact (Valuation.ne_zero_iff _).2 hm))⟩
  exact this.isAlgebraic.restrictScalars ℚ
lemma valueNeZero_310 {O : ValuationSubring ℂ} (G : TwoFamGenSymData c₀ T O) : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun e => by
  obtain ⟨-, U, hU, h⟩ := G
  obtain ⟨c, hc⟩ := hU.2 none
  simpa [F.totalDegreeEqAeval, e] using h _ hc
lemma valuationEqOne_63 (H : MatrixCoreConditionCondition) (hT : T ∈ detEqUniv g r) {k : ℕ} (hM : M = 4 * k) (mvPolynomialInProof : k ≠ 0) {O : ValuationSubring ℂ}
    (h2 : O.valuation 2 = 1) (G : TwoFamGenSymData c₀ T O) {L : ℕ} (hLNonneg : L ≠ 0) (a : LtImpl (g + r)) :
    O.valuation (mulNotMemNonunits L c₀ T a) ≤ 1 ∧ ∃ m, O.valuation (mulNotMemNonunits L c₀ T (a + (2 * L : ℤ) • inrGtEqMatrix m)) = 1 := by
  have h0 := valueNeZero_310 G
  obtain ⟨h1, U, ⟨⟨U₀, q, hq⟩, hU⟩, h⟩ := G
  have le := fun c => (O.valuation_le_one_iff _).2 (h1 c)
  refine addEqOne_31 _ H hT h0 hM mvPolynomialInProof h2 (subgroupInProof_68 _ H hT h0 hM mvPolynomialInProof (fun c => le _) fun a => ?_) (fun o c hc _ => ?_) hLNonneg a
  · obtain ⟨c, h1, h2⟩ := q.2 a
    exact ⟨c, h2, h _ (hq c h1)⟩
  · obtain ⟨c', h1⟩ := hU o
    exact le_antisymm (le _) ((h _ h1).symm.le.trans (hc c'))
end placeDistinct

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : LtImpl (g + r) → F}
def addCasesSym (ζ : ℤ → F) (u : LtImpl (g + r) → F) (x : LtImpl (g + r)) (c : LtImpl g) : F := ζ (aevalIdentity_2 x (inrGtEqMatrix c)) * u (inrGtEqMatrix c + x)
lemma aevalIdentity_792 (S : subringInProof_5 (2 * l) ζ u) (x y : LtImpl (g + r)) (a b c s : LtImpl g) :
    2 ^ g * (addCasesSym ζ u (x + y) (l • a) * addCasesSym ζ u (x - y) (l • b) * u (inrGtEqMatrix (l • c)) *
      u (inrGtEqMatrix (l • ((2 : ℤ) • s - a - b - c)))) =
      ∑ m : idealMvPowerSeries_2 g → Fin 2, ζ (16 * l ^ 2 * S.cardEqSum.choose m - 4 * l ^ 2 * aevalIdentity_2 (inrGtEqMatrix s : LtImpl (g + r)) (inrGtEqMatrix (relIndexIdentity m))) *
        (addCasesSym ζ u y (l • (a - s + (2 : ℤ) • relIndexIdentity m)) * addCasesSym ζ u y (l • (s - b - (2 : ℤ) • relIndexIdentity m)) *
          addCasesSym ζ u x (l • (s - c - (2 : ℤ) • relIndexIdentity m)) * addCasesSym ζ u x (l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m))) := by
  have R := S.cardEqSum.choose_spec (inrGtEqMatrix (l • a) + (x + y)) (inrGtEqMatrix (l • b) + (x - y)) (inrGtEqMatrix (l • c))
    (inrGtEqMatrix (l • ((2 : ℤ) • s - a - b - c))) (-(l • inrGtEqMatrix s) - x) (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  have R' := congrArg (fun t => ζ (aevalIdentity_2 (x + y) (inrGtEqMatrix (l • a))) * ζ (aevalIdentity_2 (x - y) (inrGtEqMatrix (l • b))) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [addCasesSym]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : inrGtEqMatrix (l • a) + (x + y) + (-(l • inrGtEqMatrix s) - x) + (2 * l) • inrGtEqMatrix (relIndexIdentity m) =
    inrGtEqMatrix (l • (a - s + (2 : ℤ) • relIndexIdentity m)) + y := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
  have e2 : inrGtEqMatrix (l • b) + (x - y) + (-(l • inrGtEqMatrix s) - x) + (2 * l) • inrGtEqMatrix (relIndexIdentity m) =
    -(inrGtEqMatrix (l • (s - b - (2 : ℤ) • relIndexIdentity m)) + y) := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
  have e3Impl : inrGtEqMatrix (l • c) + (-(l • inrGtEqMatrix s) - x) + (2 * l) • inrGtEqMatrix (relIndexIdentity m) = -(inrGtEqMatrix (l • (s - c - (2 : ℤ) • relIndexIdentity m)) + x) := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
  have e4 : inrGtEqMatrix (l • ((2 : ℤ) • s - a - b - c)) + (-(l • inrGtEqMatrix s) - x) + (2 * l) • inrGtEqMatrix (relIndexIdentity m) =
    -(inrGtEqMatrix (l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m)) + x) := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
  rw [e1, e2, e3Impl, e4, S.even, S.even, S.even]
  have z : ζ (aevalIdentity_2 (x + y) (inrGtEqMatrix (l • a))) * ζ (aevalIdentity_2 (x - y) (inrGtEqMatrix (l • b))) *
      ζ (4 * (2 * l) ^ 2 * S.cardEqSum.choose m + 2 * (2 * l) * aevalIdentity_2 (-(l • inrGtEqMatrix s) - x) (inrGtEqMatrix (relIndexIdentity m))) =
      ζ (16 * l ^ 2 * S.cardEqSum.choose m - 4 * l ^ 2 * aevalIdentity_2 (inrGtEqMatrix s : LtImpl (g + r)) (inrGtEqMatrix (relIndexIdentity m))) *
        ζ (aevalIdentity_2 y (inrGtEqMatrix (l • (a - s + (2 : ℤ) • relIndexIdentity m)))) * ζ (aevalIdentity_2 y (inrGtEqMatrix (l • (s - b - (2 : ℤ) • relIndexIdentity m)))) *
          ζ (aevalIdentity_2 x (inrGtEqMatrix (l • (s - c - (2 : ℤ) • relIndexIdentity m)))) * ζ (aevalIdentity_2 x (inrGtEqMatrix (l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m)))) := by
    simp only [← S.pure.addLePow_4]; congr 1
    simp only [inrGtIdentity, addEqSub_4, mapSmulElim, aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_20, aevalIdentityIdentity_44, aevalIdentityIdentity_40, aevalIdentityIdentity_9, aevalIdentityIdentity_13]; ring
  simp only [addCasesSym]
  linear_combination (u (inrGtEqMatrix (l • (a - s + (2 : ℤ) • relIndexIdentity m)) + y) * u (inrGtEqMatrix (l • (s - b - (2 : ℤ) • relIndexIdentity m)) + y) *
    u (inrGtEqMatrix (l • (s - c - (2 : ℤ) • relIndexIdentity m)) + x) * u (inrGtEqMatrix (l • (a + b + c - s - (2 : ℤ) • relIndexIdentity m)) + x)) * z
lemma subDivisibility_13 (L : ℕ) (hL : Odd L) (S : subringInProof_5 (2 * L) ζ u) (H : rootsInProof (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : SubgroupCondition L ζ)
    {x x' : LtImpl (g + r)} (hw : wt (x - x') = 0) {κ : F} (hx : ∀ c, addCasesSym ζ u x ((L : ℤ) • c) = κ * addCasesSym ζ u x' ((L : ℤ) • c))
    (i : idealMvPowerSeries_2 g) : (L : ℤ) ∣ pp (x - x') i := by
  obtain ⟨a, ha⟩ : ∃ a, addCasesSym ζ u (x + x') ((L : ℤ) • a) ≠ 0 := by
    obtain ⟨m, hm⟩ := H (x + x')
    refine ⟨(2 : ℤ) • m, mul_ne_zero (isUnitInProof_23 S.pure _).ne_zero ?_⟩
    rwa [show inrGtEqMatrix ((L : ℤ) • (2 : ℤ) • m) + (x + x') = x + x' + (2 * L : ℤ) • inrGtEqMatrix m by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module]
  have w : ∀ d : LtImpl (g + r), wt d = 0 → ∀ c, W ζ (fun a => u (inrGtEqMatrix a)) (pp d) c = addCasesSym ζ u d c := fun d hd c => by
    have := S.low (inrGtEqMatrix (c + pp d)) (d - inrGtEqMatrix (pp d)) (by simp) (by simp [hd])
    rw [aevalIdentityIdentity_55, map_sub, addEqA, sub_self, aevalIdentityEqZero_7, S.pure.z0, one_mul,
      show inrGtEqMatrix (c + pp d) + (d - inrGtEqMatrix (pp d)) = inrGtEqMatrix c + d by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module] at this
    rw [W, addCasesSym, aevalIdentityIdentity_55, this]
  have := inj L hL S.pure H.appIdentity_4 h2 hP (x := pp (x - x')) (x' := pp (x' - x'))
    (κ := κ ^ 2 * addCasesSym ζ u (x' + x') ((L : ℤ) • a) / addCasesSym ζ u (x + x') ((L : ℤ) • a)) (fun b => by
      rw [w _ hw, w _ (by simp)]
      obtain ⟨m, hm⟩ := H.appIdentity_4 ((L : ℤ) • (a + b))
      obtain ⟨m', hm'⟩ := H.appIdentity_4 0
      rw [show (L : ℤ) • (a + b) + (2 * L : ℤ) • m = (L : ℤ) • (a + b + (2 : ℤ) • m) by module] at hm
      rw [show (0 : LtImpl g) + (2 * L : ℤ) • m' = (L : ℤ) • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) by
        module] at hm'
      have R := aevalIdentity_792 S x x' a b (a + b + (2 : ℤ) • m) (a + b + m + m')
      have R' := congrArg (fun t => κ ^ 2 * t) (aevalIdentity_792 S x' x' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
      simp only [Finset.mul_sum] at R'
      have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx]; ring).trans R'.symm)
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
      linear_combination E) i
  simpa only [sub_self, map_zero, sub_zero] using this
end inj

end OptimalSubvarieties.hPowIdentity_8
