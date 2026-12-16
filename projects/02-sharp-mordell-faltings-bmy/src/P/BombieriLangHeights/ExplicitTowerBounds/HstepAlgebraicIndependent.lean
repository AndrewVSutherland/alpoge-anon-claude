module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.IdealSheafHeights.IsIntegral
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.ExplicitHeights.LiftLangCondition Arithmetic.CharZeroIntermediateFieldCondition_4.AlgebraicImpl
open Fintype (card)

namespace ArithmeticCondition_78

variable {M γ : Type} [Field M] [CharZero M]

theorem aevalEqPolynomial_6 (x : M) (y : γ → M) (H : MvPolynomial (Option γ) ℤ) :
    aeval (fun o : Option γ => o.elim x y) H = ((optionEquivLeft ℤ γ H).map (aeval y).toRingHom).eval x := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem injectiveAeval_2 {y : γ → M} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval y : MvPolynomial γ ℤ →ₐ[ℤ] M) :=
  hy.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int

theorem boundedDegree_55 {σ : Type} {g h c : ℕ} {F : MvPolynomial σ ℤ} (hF : Bounded g F) (hc : c ≤ 2 ^ h) :
    Bounded (h + g) (c • F) := by
  have hC : Bounded h (C (c : ℤ) : MvPolynomial σ ℤ) :=
    (boundedDegree_2 σ σ h h 0 0).2.2.2.1 c (by simpa using hc)
  have e : c • F = C (c : ℤ) * F := by rw [map_natCast, nsmul_eq_mul]
  rw [e]
  exact (boundedDegree_2 σ σ h g (C (c : ℤ)) F).2.2.2.2.2.2.1 hC hF

theorem boundedDegreePolynomial_2 {g : ℕ} {Q : Polynomial (MvPolynomial γ ℤ)} (hQ : NatDegreeBoundedDegreeCondition g Q)
    (j n : ℕ) : Bounded (g * g + g) ((Polynomial.derivative^[j] Q).coeff n) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases h0 : Q.coeff (n + j) = 0
  · rw [h0, smul_zero]
    exact (boundedDegree_2 γ γ _ 0 0 0).2.1
  have hle : n + j ≤ g := (Polynomial.le_natDegree_of_ne_zero h0).trans hQ.1
  refine boundedDegree_55 (hQ.2 _) ?_
  calc (n + j).descFactorial j ≤ (n + j) ^ j := Nat.descFactorial_le_pow _ _
    _ ≤ (2 ^ g) ^ j := Nat.pow_le_pow_left (hle.trans Nat.lt_two_pow_self.le) j
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem natDegreeNeAeval {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : AlgOfSize g y x) :
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ g ∧
      (∀ j n, Bounded (g * g + g) ((Polynomial.derivative^[j] P).coeff n)) ∧ aeval y P.leadingCoeff ≠ 0 ∧
        (P.map (aeval y).toRingHom).eval x = 0 ∧ (P.map (aeval y).toRingHom).derivative.eval x ≠ 0 := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
  set Q := optionEquivLeft ℤ γ H with hcposInProof_4
  have hQ : NatDegreeBoundedDegreeCondition g Q := (boundedDegree_2 γ γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H boundedDegree_138
  set f : MvPolynomial γ ℤ →+* M := (aeval y).toRingHom with eNNReal_17
  have hf : Function.Injective f := injectiveAeval_2 hy
  have hAevalGtElim : Q ≠ 0 := fun h => hH0 ((optionEquivLeft ℤ γ).injective (h.trans (map_zero _).symm))
  set matrixInProof_958 := Q.map f with coefInProof_2
  have hPolynomialDistinct_8 : matrixInProof_958 ≠ 0 := by rw [Ne, coefInProof_2, Polynomial.map_eq_zero_iff hf]; exact hAevalGtElim
  have hEvalIdentity_56 : matrixInProof_958.eval x = 0 := by rw [coefInProof_2, eNNReal_17, ← aevalEqPolynomial_6]; exact hAevalIdentity_5
  have ex : ∃ j, (Polynomial.derivative^[j] matrixInProof_958).eval x ≠ 0 := by
    refine ⟨matrixInProof_958.natDegree, ?_⟩
    have hdegImpl : (Polynomial.derivative^[matrixInProof_958.natDegree] matrixInProof_958).natDegree ≤ 0 :=
      (Polynomial.natDegree_iterate_derivative matrixInProof_958 matrixInProof_958.natDegree).trans (by omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero hdegImpl, Polynomial.eval_C, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.leadingCoeff_ne_zero.2 hPolynomialDistinct_8)
  have hm0 : Nat.find ex ≠ 0 := fun h => (h ▸ Nat.find_spec ex) hEvalIdentity_56
  set k := Nat.find ex - 1
  have hk : (Polynomial.derivative^[k] matrixInProof_958).eval x = 0 := not_not.1 (Nat.find_min ex (by omega))
  have hk1Impl : (Polynomial.derivative (Polynomial.derivative^[k] matrixInProof_958)).eval x ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative k matrixInProof_958]
    have hk' : k.succ = Nat.find ex := by omega
    rw [hk']
    exact Nat.find_spec ex
  have hSubringGtMvPolynomial : (Polynomial.derivative^[k] Q).map f = Polynomial.derivative^[k] matrixInProof_958 :=
    (Polynomial.iterate_derivative_map Q f k).symm
  have hP0 : Polynomial.derivative^[k] Q ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero] at hSubringGtMvPolynomial
    rw [← hSubringGtMvPolynomial, Polynomial.derivative_zero, Polynomial.eval_zero] at hk1Impl
    exact hk1Impl rfl
  refine ⟨Polynomial.derivative^[k] Q, (Polynomial.natDegree_iterate_derivative Q k).trans (by have := hQ.1; omega),
    fun j n => ?_, ?_, by rw [hSubringGtMvPolynomial]; exact hk, by rw [hSubringGtMvPolynomial]; exact hk1Impl⟩
  · rw [← Function.iterate_add_apply]
    exact boundedDegreePolynomial_2 hQ _ n
  · have := hf.ne (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rwa [map_zero] at this

theorem aevalToRingHom_8 {y : γ → M} {P : Polynomial (MvPolynomial γ ℤ)} (hl : aeval y P.leadingCoeff ≠ 0) :
    (P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).Monic := by
  have e : (P.map (aeval y).toRingHom).leadingCoeff = aeval y P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  rw [← e]
  exact Polynomial.monic_mul_leadingCoeff_inv fun h => hl (by rw [← e, h, Polynomial.leadingCoeff_zero])

theorem quotOfSizeAeval_4 {y : γ → M} {s : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (hb : ∀ n, Bounded s (P.coeff n))
    (hl : aeval y P.leadingCoeff ≠ 0) (n : ℕ) :
    QuotOfSize s y ((P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).coeff n) := by
  refine ⟨P.coeff n, P.leadingCoeff, hb n, hb _, hl, ?_⟩
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp

theorem isAlgebraicIntermediateField {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH0, -, hAevalIdentity_5⟩ := hx
  by_contra h
  have hind := (hy.option_iff_transcendental x).2 h
  have hmapImpl : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind (by rw [MvPolynomial.aeval_map_algebraMap, map_zero]; exact hAevalIdentity_5)
  exact hH0 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (hmapImpl.trans (map_zero _).symm))

theorem isAlgebraicGtElim {y : γ → M} {x : M} (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x)
    (F : MvPolynomial (Option γ) ℤ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (aeval (fun o : Option γ => o.elim x y) F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simpa using isAlgebraic_algebraMap (A := M) (r : Algebra.adjoin ℚ (Set.range y))
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p o hp =>
    rw [map_mul]
    refine hp.mul ?_
    cases o with
    | none => simpa using hx
    | some i =>
      simpa using isAlgebraic_algebraMap (A := M)
        (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range y))

theorem cardLePow {a : ℕ} {G : ℕ → ℕ} (hT : lamInProof a G) (g : ℕ) : 2 * (g * g + g) + 2 ≤ G g := by
  refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : g + 2 ≤ a + g + 2) 4).trans (hT.matrixEqFinitePlace g))
  have h : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
  have h2 : 2 ≤ (g + 2) ^ 2 := le_trans (by omega : 2 ≤ g + 2) (Nat.le_self_pow (by norm_num) _)
  have h3 : 2 * (g * g + g) + 2 ≤ (g + 2) ^ 2 * 2 := by
    rw [show (g + 2) ^ 2 = (g + 2) * (g + 2) by ring]
    nlinarith
  rw [h]
  exact h3.trans (Nat.mul_le_mul_left _ h2)

end ArithmeticCondition_78

open ArithmeticCondition_78 in
theorem hstepAlgebraicIndependent : ArithmeticCondition_78 := by
  intro valuationWithZero_4 hcardToFinset a G G' hstepImpl M γ ι _ _ _ O n g t e ξ R hO ht hn he hR
  have hT := hstepImpl.1
  set y : γ → M := t ∘ e with cardInProof_146
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e he
  have bGt := hT.field M n t ht hn
  have hγ : card γ ≤ a := (Fintype.card_le_of_injective e he).trans (by rw [Fintype.card_fin]; exact hn)
  have coef : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {s : ℕ} {c : M}, s ≤ G' g → c ≠ 0 →
      QuotOfSize s y c → (c ∈ R ∨ c⁻¹ ∈ R) ∧ IsIntegral R (D c / c) := by
    rintro D hD s c hs hc ⟨u, v, hu, hvImpl, hv0Impl, huv⟩
    have hu0 : aeval y u ≠ 0 := fun h => hc ((mul_eq_zero.1 (huv.trans h)).resolve_left hv0Impl)
    have hq : QuotOfSize (G' g) y c := ⟨u, v, boundedDegree hs hu, boundedDegree hs hvImpl, hv0Impl, huv⟩
    have hDegreeOfNeZero : QuotOfSize (G' g) y c⁻¹ :=
      ⟨v, u, boundedDegree hs hvImpl, boundedDegree hs hu, hu0, by rw [← huv, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    refine ⟨?_, (hR.2.2.2 D hD).2 c hq⟩
    rcases O.mem_or_inv_mem c with h | h
    · exact Or.inl (hR.2.2.1 c hq h)
    · exact Or.inr (hR.2.2.1 c⁻¹ hDegreeOfNeZero h)
  have differentiableOnEqExp : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : M, AlgOfSize g y x →
      IsIntegral R (D x / x) := by
    intro D hD x hx
    by_cases hx0 : x = 0
    · rw [hx0, div_zero]
      exact isIntegral_zero
    obtain ⟨P, hPdeg, hPb, hPl, hPx, hNatDegreeLeN⟩ := natDegreeNeAeval hy hx
    set p := P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹ with optionEquivLeftInProof_9
    have hpmImpl : p.Monic := aevalToRingHom_8 hPl
    have hpx : p.eval x = 0 := by rw [optionEquivLeftInProof_9, Polynomial.eval_mul, hPx, zero_mul]
    have hpd : p.derivative.eval x = (P.map (aeval y).toRingHom).derivative.eval x * (aeval y P.leadingCoeff)⁻¹ := by
      rw [optionEquivLeftInProof_9, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact mul_ne_zero hNatDegreeLeN (inv_ne_zero hPl)
    set A : MvPolynomial (Option γ) ℤ := rename some P.leadingCoeff with toFinsetInProof_2
    set B : MvPolynomial (Option γ) ℤ := X none * (optionEquivLeft ℤ γ).symm (Polynomial.derivative P) with maxInProof_117
    have hMem_22 : aeval (fun o : Option γ => o.elim x y) A = aeval y P.leadingCoeff := by
      rw [toFinsetInProof_2, aeval_rename]
      rfl
    have hLogBound_49 : aeval (fun o : Option γ => o.elim x y) B = x * (P.map (aeval y).toRingHom).derivative.eval x := by
      rw [maxInProof_117, map_mul, aeval_X, aevalEqPolynomial_6, AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map]
      rfl
    have hB0 : aeval (fun o : Option γ => o.elim x y) B ≠ 0 := by
      rw [hLogBound_49]
      exact mul_ne_zero hx0 hNatDegreeLeN
    have hBA : aeval (fun o : Option γ => o.elim x y) B * (x * p.derivative.eval x)⁻¹ =
        aeval (fun o : Option γ => o.elim x y) A := by
      rw [hLogBound_49, hMem_22, hpd]
      field_simp
    have hsA : Bounded (g * g + g) A :=
      (boundedDegree_2 γ (Option γ) (g * g + g) 0 P.leadingCoeff 0).2.2.2.2.2.2.2.2.2.1 (hPb 0 P.natDegree) some
    have hsB : Bounded (2 * (g * g + g) + 2) B := by
      have hB' : Bounded (2 * (g * g + g) + 1) ((optionEquivLeft ℤ γ).symm (Polynomial.derivative P)) := by
        refine (boundedDegree_2 γ γ (g * g + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ⟨(Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans (hPdeg.trans (Nat.le_add_left _ _))),
          fun k => hPb 1 k⟩
      have hX1 : Bounded 1 (X none : MvPolynomial (Option γ) ℤ) := (boundedDegree_2 (Option γ) (Option γ) 1 1 0 0).2.2.1 none
      have := (boundedDegree_2 (Option γ) (Option γ) 1 (2 * (g * g + g) + 1) (X none) _).2.2.2.2.2.2.1 hX1 hB'
      rwa [show 1 + (2 * (g * g + g) + 1) = 2 * (g * g + g) + 2 by ring] at this
    have heightLeFinrank := cardLePow hT g
    have hquot : QuotOfSize (G g) (fun o : Option γ => o.elim x y) (x * p.derivative.eval x)⁻¹ :=
      ⟨A, B, boundedDegree (by linarith) hsA, boundedDegree heightLeFinrank hsB, hB0, hBA⟩
    have hxt : AlgOfSize g t x := by
      obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
      refine ⟨rename (Option.map e) H, fun h => hH0 (rename_injective _ (Option.map_injective he)
        (h.trans (map_zero _).symm)), (boundedDegree_2 (Option γ) (Option (Fin n)) g 0 H 0).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 _, ?_⟩
      have hcomp : (fun o : Option (Fin n) => o.elim x t) ∘ Option.map e = fun o : Option γ => o.elim x y := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, hcomp]
      exact hAevalIdentity_5
    have am := hT.algOfSizeNatAbs ⟨M, Fin n, t, ht.1⟩ g x x hxt hxt
    have hwt : ∀ l, AlgOfSize (G g) t ((fun o : Option γ => o.elim x y) l) := by
      rintro (_ | i)
      · exact algOfSize (hT.bLePow 1 g) hxt
      · exact am.2.2.2.2.1 (e i)
    have hcard : card (Option γ) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_option]
      nlinarith
    have hBGtIdentity := bGt.quot (G g) (Option γ) _ _ hcard hwt hquot
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (x * p.derivative.eval x)⁻¹ := by
      have hxa := isAlgebraicIntermediateField hy hx
      have hDerivativeIdentity_6 : (x * p.derivative.eval x)⁻¹ =
          aeval (fun o : Option γ => o.elim x y) A / aeval (fun o : Option γ => o.elim x y) B :=
        eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hBA)
      rw [hDerivativeIdentity_6, div_eq_mul_inv]
      exact (isAlgebraicGtElim hxa A).mul (IsAlgebraic.inv_iff.2 (isAlgebraicGtElim hxa B))
    have houseInProof_10 := bGt.base (G (G g)) γ y _ hy (fun l => algOfSize (hT.bLePow 1 _) (hwt (some l))) hBGtIdentity halg
    obtain ⟨Q, -, hQb, hQl, hQx, -⟩ := natDegreeNeAeval hy houseInProof_10
    set q := Q.map (aeval y).toRingHom * Polynomial.C (aeval y Q.leadingCoeff)⁻¹ with circleMapInProof_6
    have hqm : q.Monic := aevalToRingHom_8 hQl
    have evalDerivative_2 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by rw [circleMapInProof_6, Polynomial.eval_mul, hQx, zero_mul]
    have hs1 : g * g + g ≤ G' g := by
      have h1 : G g ≤ G' g := hstepImpl.le (i := 1) (b := g) (b' := g) (by norm_num) le_rfl
      linarith
    have hs2Impl : G (G (G g)) * G (G (G g)) + G (G (G g)) ≤ G' g := by
      have h4 : G (G (G (G g))) ≤ G' g := hstepImpl.le (i := 4) (b := g) (b' := g) (by norm_num) le_rfl
      have := cardLePow hT (G (G (G g)))
      linarith
    refine isIntegralInProof_48 D valuationWithZero_4 hR.1 (hR.2.2.2 D hD).1 hpmImpl hqm ?_ hx0 hpx hd evalDerivative_2
    rintro c (hc | hc) <;> obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    · exact coef D hD hs1 (Polynomial.mem_support_iff.1 hk) (quotOfSizeAeval_4 (fun n => hPb 0 n) hPl k)
    · exact coef D hD hs2Impl (Polynomial.mem_support_iff.1 hk) (quotOfSizeAeval_4 (fun n => hQb 0 n) hQl k)
  have hfin : {x | AlgOfSize g y x ∧ x ∈ O}.Finite := (hcardToFinset M γ g y hy).1.subset fun x hx => hx.1
  set T := hfin.toFinset
  have hIsDedekindDomainIff : ∀ x, x ∈ (T : Set M) ↔ AlgOfSize g y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set M) = Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set M), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs hSMemO => le_sup_right (a := R) (Algebra.subset_adjoin ((hIsDedekindDomainIff s).2 ⟨hs, hSMemO⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs => isIntegralInProof_12 le_sup_left (differentiableOnEqExp D hD s hs)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun z hz => ((hIsDedekindDomainIff z).1 hz).2) :
      R ⊔ Algebra.adjoin ℚ (T : Set M) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact isIntegralInProof_12 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hrs, -⟩ := (hIsDedekindDomainIff r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (isIntegralInProof_3 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (isIntegralInProof_12 le_sup_left (differentiableOnEqExp D hD r hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu hvImpl =>
      rw [map_add]
      exact hu.add hvImpl
    | mul u v hu' hv' hu hvImpl =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((isIntegralInProof_3 hu').mul hvImpl).add ((isIntegralInProof_3 hv').mul hu)

end Arithmetic.TowerFactorials
