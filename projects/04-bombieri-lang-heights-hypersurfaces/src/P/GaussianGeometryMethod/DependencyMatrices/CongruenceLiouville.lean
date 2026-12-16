import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 atomSupEq)

theorem expBound_17 {M : ℤ} {c : ℝ} (h : Arithmetic.intLogHeight M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (Arithmetic.intLogHeight M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h

theorem zModIdentity_88 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]

theorem congruenceLiouville : DepConditionLiouvilleCondition_7 := by
  intro varArithmetic liouvilleInProof_28 othersInProof liouvilleInProof_25 hPointRepIdentity liouvilleInProof_22 liouvilleInProof_23 liouvilleInProof_27 congruence
    liouville reduction liouvilleInProof_24
  intro A d T K s m Q' hK hT hQ hQ'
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
  obtain ⟨hw, hsum, -⟩ := varArithmetic.uniformMordellCountSharpEqRoot T s m hT
  let g : AtomRulesTheory.RelativeInequalityAt T → G.DepTightData T.dep (T.ι → ℤ) :=
    G.DepTightData.map fun v : AtomRulesTheory.Pt T => polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v.1
  have hok : ∀ x ∈ (AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map (fun x => x.map g), x.ForAllDataInProof a.SubringLamCondition := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact submoduleInProof_6.ForAllDataInProof.accCard (q := fun i => a.SubringLamCondition (g i)) (fun i hi => (submoduleInProof_6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have heightLeFinrank : (((AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map fun x => x.map g).map subalgebraMvPolynomial_2).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (subalgebraMvPolynomial_2 ∘ fun x : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T) => x.map g) = subalgebraMvPolynomial_2 := funext fun x => atomSupEq g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realInProof_31, hPowBound_76, E', hEImpl, hred⟩ :=
    reduction a hN hsh V ((AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map fun x => x.map g) M hok heightLeFinrank hM hMatrixDistinct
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

end Arithmetic.E.RuleSystemTransfer
