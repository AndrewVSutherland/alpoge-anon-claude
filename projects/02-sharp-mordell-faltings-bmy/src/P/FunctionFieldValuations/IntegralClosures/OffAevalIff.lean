import P.FunctionFieldValuations.IntegralClosures.AlgebraMapMemLoc

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V Module IsLocalRing EqOfHeqPropertyTheory Filter
open scoped Classical

namespace DegreeSingleSingleLeftInjectiveTheory
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q₀ : Fin m → valuationSubringInProof K L}

theorem finrankEqGenus (h : FiniteContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q₀) (y : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier)
    (h1 : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1)
    (h2 : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.detLog f = b'.detLog f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) :
    ∃ x ∈ subringInProof_23 W.toSubring f, ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity x = y V := by
  obtain ⟨i1Impl, i2Impl, hV, hb, -⟩ := h.basic K L W hW
  have i3Impl : ∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := fun V => (hV V).1
  obtain ⟨hfin, -, -, existsNumberFieldSubalgebra, addPos, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨-, ⟨c₀, t₀, D₀, E₀⟩, haddImpl⟩ := h.sections K L W hW f ν.tr
  have ring : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.2.1 (b.1.polynomialIdentity f) ≤ 1 → f ∈ b.ring := fun b on e =>
    ((hb b).2 f).2.1.2 ⟨on.1, e⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    (yMembership_5 (φ := V.polynomialIdentity f) (y := y V) fun P e => h1 ⟨V, P⟩ on (ring ⟨V, P⟩ on e)).and
      (aLeDegree (((hV V).2.2.1 f).1 on) (2 * V.g - 1 + ν.rangeBound V))).exists
  obtain ⟨c, addBound_2, continuousGtFderiv, subalgebraMatrixOfReal⟩ := haddImpl c₀ c₀ n
  have pole : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → f ∉ b.detLog f →
      b.2.ev (y b.1 / b.1.polynomialIdentity (c.t (b.detLog f))) = 0 := fun b on e => by
    have := oneBound_138 fun s => e (genLeDetLog_2 (.inl rfl) (ring b on s) (genMembership rfl))
    refine b.2.optionEquivLeftEqAeval ?_
    rw [map_zero, sub_zero]
    refine oneStrictBound_30 (b.1.polynomialIdentityIffValuation_2.2 (c.unit b on)) ?_ (withZeroIff.1 (hn _ on).1 b.2)
    rw [← c.closed b on, subalgebraMatrixOfReal, E₀ _ on, Finsupp.add_apply]
    omega
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => by rw [subalgebraMatrixOfReal, E₀ _ on]; exact (hn V on).2) y ⟨fun V on => by
      rw [subalgebraMatrixOfReal, E₀ _ on]
      exact withZeroExpLeExpLe (le_add_of_nonneg_left (negPart_nonneg _)) (hn V on).1, fun b b' on hcovInProof e => by
      by_cases s : f ∈ b.detLog f
      · by_cases ne : b = b'
        · rw [ne]
        have t1 : c.t (b.detLog f) = 1 := by rw [addBound_2, t₀, ite_eq_left s, one_zpow, mul_one]
        rw [← e, t1, OrderEmbOfFinCondition.redEqOne, OrderEmbOfFinCondition.redEqOne, div_one, div_one]
        exact h2 b (huniq b b' on hcovInProof e ne).1 b' (huniq b' b hcovInProof on e.symm (Ne.symm ne)).1
          ((h.contractInProof K L W hW f ν.tr _ (hb b).1).2.2.1 s) e
      · rw [pole b on s, pole b' hcovInProof (e ▸ s)]⟩
  refine ⟨x, (addPos x).2 ⟨(existsNumberFieldSubalgebra x).2 fun Q e => ?_, fun V on => (hx' V on).1⟩, fun V on => (hx' V on).2⟩
  simpa [continuousGtFderiv, D₀, valueEqZero_678 e] using withZeroIff.1 hx Q

theorem idealSheafData_3 (h : FiniteContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q₀) (b : AnalyticOnNhdSubfieldCondition L W)
    (on : b.1 ∈ isReducedCompleteOrthogonal W f) (off : b ∉ ν.N) (Q : valuationSubringInProof K L) (hQ : detLog W f (bijectiveKer W Q) = b.detLog f) (u : L)
    (hu : u ∈ b.detLog f) (o : b.2.valuationIdentity (b.1.polynomialIdentity u) = 1) (z : Q.1 u < 1) :
    (∃ c : SubringResidueFieldUnitData W f, c.D = mvPolynomialEqAeval Q ∧ c.E b.1 = mvPolynomialEqAeval b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧ Q.valuationIdentity u = 1 ∧
      ∀ Q' : valuationSubringInProof K L, detLog W f (bijectiveKer W Q') = b.detLog f → Q'.1 u < 1 → Q' = Q := by
  obtain ⟨i1Impl, i2Impl, hV, hb, hs⟩ := h.basic K L W hW
  have i3Impl : ∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := fun V => (hV V).1
  obtain ⟨-, huniq, hdegImpl, -⟩ := h.exact K L W hW f m Q₀ ν
  have only : ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f → b'.detLog f = b.detLog f → b' = b := fun b' hcovInProof e =>
    by_contra fun ne => off (huniq b b' on hcovInProof e.symm (Ne.symm ne)).1
  have tendstoGtAtTop : b.1.polynomialIdentity u ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at o
  have v1 := b.1.polynomialIdentityIffValuation_2.1 tendstoGtAtTop
  have u0 : u ≠ 0 := fun e => tendstoGtAtTop (e ▸ b.1.polynomialIdentityEqZero)
  let c : SubringResidueFieldUnitData W f :=
    { t := fun O => if O = b.detLog f then u⁻¹ else 1
      D := (natDegreeBound K u).filter fun Q' => detLog W f (bijectiveKer W Q') = b.detLog f
      E := Pi.single b.1 (mvPolynomialEqAeval b.2)
      unit := fun b' hcovInProof => by
        split_ifs with e
        · rw [only b' hcovInProof e, map_inv₀, v1, inv_one]
        · exact map_one _
      specIdentity := fun Q' => by
        rw [Finsupp.filter_apply, valuationIdentityIdentity_3]
        split_ifs <;> simp [valuationSubringInProof.valuationIdentity]
      closed := fun b' hcovInProof => by
        split_ifs with e
        · rw [only b' hcovInProof e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.redIdentity_2 v1, ← o]
          simp [valuationSubringInProof.valuationIdentity]
        · rw [OrderEmbOfFinCondition.redEqOne, show b'.2.valuationIdentity 1 = 0 by simp [valuationSubringInProof.valuationIdentity], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have continuousGtFderiv : ∀ Q', c.D Q' = if detLog W f (bijectiveKer W Q') = b.detLog f then Q'.valuationIdentity u else 0 := fun Q' => by
    rw [← valuationIdentityIdentity_3]; rfl
  have c1 : c.E b.1 = mvPolynomialEqAeval b.2 := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = 1 := by
    rw [hdegImpl c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have key : ∀ Q' : valuationSubringInProof K L, detLog W f (bijectiveKer W Q') = b.detLog f → Q'.1 u < 1 → mvPolynomialEqAeval Q' = c.D := fun Q' e z' =>
    dEqE (fun R => by
      rw [continuousGtFderiv, Finsupp.single_apply]
      split_ifs with e1 e2 e2
      · exact e1 ▸ (Q'.valuationIdentityPos u0).2 z'
      · exact (e2 (e1 ▸ e)).elim
      · exact (R.vAddIffValuation u).2 (((hs R).2 u).2.1.1
          ((h.contractInProof K L W hW f ν.tr _ (hs R).1).2.2.1 (e2 ▸ hu))).1
      · rfl) (by rw [deg, Finsupp.degree_single])
  refine ⟨⟨c, (key Q hQ z).symm, c1, c0⟩, ?_, fun Q' e z' => ?_⟩
  · have := continuousGtFderiv Q
    rwa [← key Q hQ z, Finsupp.single_eq_same, ite_eq_left hQ, eq_comm] at this
  · exact Finsupp.single_left_injective one_ne_zero ((key Q' e z').trans (key Q hQ z).symm)

theorem aevalIff_4 (h : FiniteContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q₀) (b : AnalyticOnNhdSubfieldCondition L W)
    (on : b.1 ∈ isReducedCompleteOrthogonal W f) (off : b ∉ ν.N) (Q : valuationSubringInProof K L) (hQ : detLog W f (bijectiveKer W Q) = b.detLog f) :
    ∃ u ∈ b.detLog f, b.2.valuationIdentity (b.1.polynomialIdentity u) = 1 ∧ Q.1 u < 1 := by
  obtain ⟨i1Impl, i2Impl, hV, hb, hs⟩ := h.basic K L W hW
  have i3Impl : ∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨hsecImpl, ⟨c₀, -, -, E₀⟩, haddImpl⟩ := h.sections K L W hW f ν.tr
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    aLeDegree (((hV V).2.2.1 f).1 on) (2 * V.g + 1 + ν.rangeBound V)).exists
  obtain ⟨c, -, -, subalgebraMatrixOfReal⟩ := haddImpl c₀ c₀ n
  have hd : ∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g + 1 + ν.rangeBound V ≤ (c.E V).degree := fun V on => by
    rw [subalgebraMatrixOfReal, E₀ _ on]; exact hn V on
  obtain ⟨y, hy, y1Impl, y0Impl⟩ := withZeroIdentity_6 h.matrixNeZero (c.E b.1) (detLogIff ν.N b.1) (P := b.2) (mt pairIff.1 off)
    (le_trans (add_le_add_right (cardEqFilter ν b.1) _) (hd _ on))
  have zero : ∀ b' ∈ ν.N, b'.2.ev ((Pi.single b.1 y : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier) b'.1 / b'.1.polynomialIdentity (c.t (b'.detLog f))) = 0 := by
    obtain ⟨V, P⟩ := b
    rintro ⟨V', P'⟩ hN
    by_cases s : V' = V
    · subst s
      rw [Pi.single_eq_same]
      refine P'.optionEquivLeftEqAeval ?_
      rw [map_zero, sub_zero]
      refine oneStrictBound_30 (V'.polynomialIdentityIffValuation_2.2 (c.unit ⟨V', P'⟩ on)) ?_ (y0Impl P' (pairIff.2 hN))
      exact (sub_one_lt _).trans_eq (c.closed ⟨V', P'⟩ on)
    · rw [Pi.single_eq_of_ne s]
      exact P'.optionEquivLeftEqAeval (by simp)
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => le_trans (by omega) (hd V on)) (Pi.single b.1 y) ⟨fun V _ => by
      by_cases s : V = b.1
      · subst s
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne s]
        exact zero_mem _, fun b₁ b₂ hBoxIdentity hLamIdentity_9 e => by
      by_cases ne : b₁ = b₂
      · rw [ne]
      · rw [zero _ (huniq _ _ hBoxIdentity hLamIdentity_9 e ne).1, zero _ (huniq _ _ hLamIdentity_9 hBoxIdentity e.symm (Ne.symm ne)).1]⟩
  have mem : x / c.t (b.detLog f) ∈ b.detLog f :=
    ((hsecImpl c).2 x hx fun V on => (hx' V on).1).1 _ (hb b).1 ((hb b).2 f).1
  generalize hu : x / c.t (b.detLog f) = u at mem
  have o : b.2.1 (b.1.polynomialIdentity u) = WithZero.exp (-1) := by
    rw [← hu, b.1.redIdentity_3 (hx' _ on).1 (c.unit b on), (hx' _ on).2, Pi.single_eq_same, map_div₀, y1Impl,
      b.2.subtypeIdentity (b.1.polynomialIdentityIffValuation_2.2 (c.unit b on)), ← c.closed b on, ← WithZero.exp_sub, sub_sub_cancel_left]
  have lw := h.contractInProof K L W hW f ν.tr _ (hb b).1
  have hRangeEqZMod : u ∈ b.1.V := (((hb b).2 u).2.1.1 (lw.2.2.1 mem)).1
  obtain ⟨q1Impl, q2Impl⟩ := ((hs Q).2 u).2.2.1 (((lw.2.2.2.2.2.2.2.1 _ (hs Q).1).1 hQ.symm u mem).2
    (((hb b).2 u).2.2.2 ⟨hRangeEqZMod, OfSubmoduleQuotientExpEqOneTheory.valuationLtOne_8.2 o.le⟩))
  have artinLSeriesCutOutInWeight_3 : Q.ev u ∈ W := (W.valuation_le_one_iff _).1 q2Impl.le
  refine ⟨u - algebraMap K L (Q.ev u), sub_mem mem (algebraMapMemLoc artinLSeriesCutOutInWeight_3), ?_, Q.specMapIdentity q1Impl⟩
  rw [b.1.redIdentity hRangeEqZMod ((b.1.above _).2 artinLSeriesCutOutInWeight_3), b.1.polynomialIdentityEqAlgebraMap ⟨_, artinLSeriesCutOutInWeight_3⟩,
    (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 q2Impl), map_zero, sub_zero, valuationIdentityIdentity_10 o, neg_neg]

end DegreeSingleSingleLeftInjectiveTheory

theorem offAevalIff (h : FiniteContractData) : ValuationSubringFintyCondition := by
  intro K L _ _ _ _ _ _ W hW f m Q₀ ν
  refine ⟨DegreeSingleSingleLeftInjectiveTheory.finrankEqGenus h hW ν, fun b on off Q hQ =>
    ⟨?_, fun u hu o z => (DegreeSingleSingleLeftInjectiveTheory.idealSheafData_3 h hW ν b on off Q hQ u hu o z).2⟩⟩
  obtain ⟨u, hu, o, z⟩ := DegreeSingleSingleLeftInjectiveTheory.aevalIff_4 h hW ν b on off Q hQ
  exact (DegreeSingleSingleLeftInjectiveTheory.idealSheafData_3 h hW ν b on off Q hQ u hu o z).1

end Arithmetic.FunctionFieldValuations
