import P.GaussianGeometryMethod.DependencyMatrices.ConstantMConditionAuxiliary

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial Arithmetic.E.RuleSystemTransfer
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 atomSupEq)

open AtomRulesTheory in
def ArithmeticPrimeCondition_3 (T : FinDecDepRulesData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m Q : ℕ) (J : ℝ) (𝒲 : List (submoduleInProof_6 (RelativeInequalityAt T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic.intLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic.E.AdmLogSmallRulesData T Q J q y e →
    ∃ L : RelativeInequalityAtArithmeticData T s m (fun v l => Arithmetic.intLogHeight (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ)
          (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) ∧
          ResidueGeometry.IsUniformLocal (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic.E.ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.DepForAllDataCondition_2 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q' : ℕ} {𝒲 : List (submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T))}

theorem filterVarArithmetic_2 (K : RealDepData d T.n) (hK : K.Std) (hT : AtomRulesTheory.OrderReductionHypotheses T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) (hsum : (𝒲.map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3) :
    ArithmeticPrimeCondition_3 T s m Q' K.J 𝒲 := by
  have arithmeticCondition : ArithmeticCondition_8 := filterInProof_2.arithmeticCondition varArithmetic
  have liouvilleInProof_2 : ArithmeticCondition_7 := filterInProof_2.liouvilleInProof_2 varArithmetic arithmeticCondition
  have liouvilleInProof_44 : SubgroupEquivCardCondition_2 := filterInProof_2.liouvilleInProof_44 varArithmetic
  have liouvilleInProof_3 : FamDistCondition := filterInProof_2.liouvilleInProof_3 varArithmetic arithmeticCondition
  have liouvilleInProof_75 : TopBotCondition_5 := filterInProof_2.liouvilleInProof_75 varArithmetic
  have liouvilleInProof_73 : TopBotCondition_6 := filterInProof_2.liouvilleInProof_73 varArithmetic
  have liouvilleInProof_9 : DepCondition_10 := filterInProof_2.liouvilleInProof_9 varArithmetic liouvilleInProof_73
  have liouvilleInProof_13 : PrimesLocCondition := filterInProof_2.liouvilleInProof_13 varArithmetic
  have liouvilleInProof_17 : StdLogCondition := filterInProof_2.liouvilleInProof_17 varArithmetic liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have upperBound : PrimesSubCondition_2 := filterInProof_2.upperBound varArithmetic
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCondition := filterInProof_2.linearIndependentFintypeCardLe varArithmetic
  have liouvilleInProof : DepCondition_3 := filterInProof_2.liouvilleInProof varArithmetic
  have liouvilleInProof_38 : DepCondition_4 := filterInProof_2.liouvilleInProof_38 varArithmetic liouvilleInProof
  have liouvilleInProof_4 : DepCondition_5 := filterInProof_2.liouvilleInProof_4 varArithmetic liouvilleInProof
  have liouvilleInProof_12 : DepCondition_8 := filterInProof_2.liouvilleInProof_12 varArithmetic liouvilleInProof liouvilleInProof_4
  have liouvilleInProof_41 : DepStdCondition_4 := filterInProof_2.liouvilleInProof_41 varArithmetic liouvilleInProof liouvilleInProof_2
  have pointRep : DepStdCondition := filterInProof_2.pointRep varArithmetic liouvilleInProof arithmeticCondition liouvilleInProof_17
  have liouvilleInProof_14 : DepPrimesCondition := filterInProof_2.liouvilleInProof_14 varArithmetic liouvilleInProof liouvilleInProof_13
  have liouvilleInProof_15 : DepPrimesCondition_4 := filterInProof_2.liouvilleInProof_15 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 liouvilleInProof_13 liouvilleInProof_14
  have liouvilleInProof_11 : DepPrimesCondition_2 := filterInProof_2.liouvilleInProof_11 varArithmetic liouvilleInProof liouvilleInProof_38 liouvilleInProof_44
  have liouvilleInProof_16 : DepPrimesCondition_5 := filterInProof_2.liouvilleInProof_16 varArithmetic liouvilleInProof_15
  have liouvilleInProof_40 : DepPrimesCondition_3 := filterInProof_2.liouvilleInProof_40 varArithmetic arithmeticCondition liouvilleInProof_15 liouvilleInProof_11 liouvilleInProof_16
  have liouvilleInProof_42 : DepPrimesCondition_7 := filterInProof_2.liouvilleInProof_42 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_12 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_36 : DepPrimesCondition_9 := filterInProof_2.liouvilleInProof_36 varArithmetic liouvilleInProof liouvilleInProof_38 liouvilleInProof_75 liouvilleInProof_15
  have liouvilleInProof_34 : DepPrimesCondition_6 := filterInProof_2.liouvilleInProof_34 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_39 : DepPrimesCondition_8 := filterInProof_2.liouvilleInProof_39 varArithmetic liouvilleInProof liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 liouvilleInProof_73
  have liouvilleInProof_37 : DepPrimesCondition_10 := filterInProof_2.liouvilleInProof_37 varArithmetic liouvilleInProof liouvilleInProof_38 liouvilleInProof_75
  have liouvilleInProof_72 : DepMatrixCondition_6 := filterInProof_2.liouvilleInProof_72 varArithmetic
  have liouvilleInProof_25 : DepMatrixCondition_2 := filterInProof_2.liouvilleInProof_25 varArithmetic
  have liouvilleInProof_32 : DepSpecialisesElimCondition := filterInProof_2.liouvilleInProof_32 varArithmetic liouvilleInProof_25
  have liouvilleInProof_19 : DepMatrixCondition_3 := filterInProof_2.liouvilleInProof_19 varArithmetic liouvilleInProof liouvilleInProof_4 arithmeticCondition liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_33 : DepMatrixCondition_4 := filterInProof_2.liouvilleInProof_33 varArithmetic arithmeticCondition liouvilleInProof_2
  have liouvilleInProof_22 : DepStdCondition_5 := filterInProof_2.liouvilleInProof_22 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 arithmeticCondition liouvilleInProof_33
  have liouvilleInProof_20 : DepCondition_7 := filterInProof_2.liouvilleInProof_20 varArithmetic liouvilleInProof_4 arithmeticCondition liouvilleInProof_25
  have liouvilleInProof_35 : DepSubCondition_2 := filterInProof_2.liouvilleInProof_35 varArithmetic
  have liouvilleInProof_8 : DepSubCondition := filterInProof_2.liouvilleInProof_8 varArithmetic liouvilleInProof liouvilleInProof_44 liouvilleInProof_35
  have liouvilleInProof_7 : DepSubgroupEquivCondition := filterInProof_2.liouvilleInProof_7 varArithmetic liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_20 liouvilleInProof_35
  have liouvilleInProof_10 : DepForAllDataCondition := filterInProof_2.liouvilleInProof_10 varArithmetic liouvilleInProof_32 liouvilleInProof_8 liouvilleInProof_7
  have liouvilleInProof_21 : DepIntegralIdentityCondition := filterInProof_2.liouvilleInProof_21 varArithmetic arithmeticCondition liouvilleInProof_2 liouvilleInProof_10 upperBound
  have corner : DepDistCondition := filterInProof_2.corner varArithmetic liouvilleInProof liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_23 : DepCondition_9 := filterInProof_2.liouvilleInProof_23 varArithmetic arithmeticCondition liouvilleInProof_72 liouvilleInProof_10
  have liouvilleInProof_27 : DepDepConditionCondition := filterInProof_2.liouvilleInProof_27 varArithmetic liouvilleInProof_8 liouvilleInProof_7
  have congruence : ToBlocksCondition := filterInProof_2.congruence varArithmetic liouvilleInProof liouvilleInProof_4 arithmeticCondition liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_19 liouvilleInProof_20 liouvilleInProof_8 liouvilleInProof_7
  have liouville : Liouville := filterInProof_2.liouville varArithmetic liouvilleInProof liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_44 liouvilleInProof_3 linearIndependentFintypeCardLe liouvilleInProof_10 liouvilleInProof_21 corner
  have reduction : NumberFieldFinrankCondition := filterInProof_2.reduction varArithmetic liouvilleInProof liouvilleInProof_44 liouvilleInProof_8 liouvilleInProof_7
  have liouvilleInProof_28 : OrderReductionHypothesesDepCondition := filterInProof_2.liouvilleInProof_28 varArithmetic
  have othersInProof : DepStdCondition_2 := filterInProof_2.othersInProof varArithmetic
  have liouvilleInProof_24 : DepOrderReductionHypothesesCondition := filterInProof_2.liouvilleInProof_24 varArithmetic liouvilleInProof_28 othersInProof
  have hPointRepIdentity : DepStdCondition_3 := depFinrankBound liouvilleInProof liouvilleInProof_41 pointRep liouvilleInProof_15 liouvilleInProof_40 liouvilleInProof_42
    liouvilleInProof_36 liouvilleInProof_34 liouvilleInProof_39 liouvilleInProof_37
  have hN : K.LamLowDepData := hK.num
  obtain ⟨hsh, hlen, -⟩ := liouvilleInProof_28 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.subsetAdjoinInlMem
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeIntermediateField : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM hlpImpl
  have hMatrixDistinct : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (expBound_17 hlpImpl).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeIntermediateField) hN.valuePos_3.le))
  obtain ⟨a, haM, rulesInProof_11⟩ := hPointRepIdentity K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hMatrixDistinct
  refine ⟨a.q, a.q.2, haM, (hN.subInProof a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := othersInProof T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := liouvilleInProof_22 a hK hsh
  have hslImpl : ∀ r ∈ T.rules, a.IntegralIdentityLogCondition_2 r.ω := fun r hr =>
    rulesInProof_11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := liouvilleInProof_24 T a V s m Q' y e hN hT hQ hQ' hy hslImpl (liouvilleInProof_23 a hN hsh V)
    (liouvilleInProof_27 a hN hsh V) (congruence a hK hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  let g : AtomRulesTheory.RelativeInequalityAt T → G.DepTightData T.dep (T.ι → ℤ) :=
    G.DepTightData.map fun v : AtomRulesTheory.Pt T => polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v.1
  have hok : ∀ x ∈ 𝒲.map (fun x => x.map g), x.ForAllDataInProof a.SubringLamCondition := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact submoduleInProof_6.ForAllDataInProof.accCard (q := fun i => a.SubringLamCondition (g i)) (fun i hi => (submoduleInProof_6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have heightLeFinrank : ((𝒲.map fun x => x.map g).map subalgebraMvPolynomial_2).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (subalgebraMvPolynomial_2 ∘ fun x : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T) => x.map g) = subalgebraMvPolynomial_2 := funext fun x => atomSupEq g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realInProof_31, hPowBound_76, E', hEImpl, hred⟩ :=
    reduction a hN hsh V (𝒲.map fun x => x.map g) M hok heightLeFinrank hM hMatrixDistinct
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => realInProof_31 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.lamLeSig
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, valuationEqAeval_2 a.q a.PrimrecConstCondition 0 E',
    ?_, ?_, (liouvilleInProof_25 ((P : ℕ) ^ T.n) a.q a.PrimrecConstCondition 0 E' hunit).1 hEImpl, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact realInProof_31 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact hPowBound_76 h
  · rw [hN.sigIdentity_2]
    exact K.S.exact P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeIntermediateField
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.powLeF (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.powBoundInProof_15
    linarith [hσ.1, hN.starPos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sigPosInProof.le (by linarith [hσ.2, hN.lamStrictBound]) 3
      _ ≤ _ := (hN.subInProof P hPW).1
  · intro y' hy'
    have hfr : ∀ v, G.finrankIdentity T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (valuationEqAeval_2 a.q a.PrimrecConstCondition 0 E') =
        valuationEqAeval_2 a.q a.PrimrecConstCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v) E' := fun v =>
      (liouvilleInProof_25 ((P : ℕ) ^ T.n) a.q a.PrimrecConstCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v) E' hunit).2 _ fun l =>
        zModIdentity_88 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have negYInProof : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have realInProof_44 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powStrictBound_2 4) (by positivity), negYInProof]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left realInProof_44 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomSupEq] at h1
    have h2 : (x.map g).eval (fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.DepTightData.map fun v : AtomRulesTheory.Pt T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.prodGt_2 (K.S.ζ' P) (valuationEqAeval_2 a.q a.PrimrecConstCondition 0 E') K.sig) := by
      rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17]
      congr 1
      funext i
      show (K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.finrankIdentity T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (valuationEqAeval_2 a.q a.PrimrecConstCondition 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem filterVarArithmetic {S : PrimesPminLogPminData d T.n} {b C : ℕ} {J t : ℝ} (pre : submoduleInProof_22 S b C J t (100 * m ^ 3))
    (hT : AtomRulesTheory.OrderReductionHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m))
    (hsum : (𝒲.map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3) : ArithmeticPrimeCondition_3 T s m Q' J 𝒲 :=
  have normLeEval : LamExpCondition := filterInProof_2.liouvilleInProof_30 varArithmetic
  have topEqLam : SubmoduleCondition_52 := filterInProof_2.liouvilleInProof_74 varArithmetic normLeEval
  filterVarArithmetic_2 (insertRangeSubmodule S b J t (100 * m ^ 3)) ⟨topEqLam _ _ _ _ _ _ pre, filterInProof_2.liouvilleInProof_77 varArithmetic normLeEval topEqLam _ _ _ _ _ _ pre,
    filterInProof_2.liouvilleInProof_78 varArithmetic normLeEval topEqLam _ _ _ _ _ _ pre, filterInProof_2.liouvilleInProof_76 varArithmetic normLeEval topEqLam _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end Arithmetic.AbcPolynomialMethod
