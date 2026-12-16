import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.BirationalData

noncomputable section

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace equivOfMinpolyInProof

open Polynomial

theorem derivativeIdentity_53 {R : Type*} [CommRing R] [IsAddTorsionFree R] (p : Polynomial R)
    (r : R) : derivative (p.scaleRoots r) = (derivative p).scaleRoots r := by
  ext i
  simp only [coeff_derivative, coeff_scaleRoots, natDegree_derivative]
  rw [show p.natDegree - (i + 1) = p.natDegree - 1 - i by omega]
  ring

theorem scaleRootsSeparable {R : Type*} [CommRing R] [IsAddTorsionFree R] {p : Polynomial R}
    (hp : p.Separable) {r : R} (hr : IsUnit r) : (p.scaleRoots r).Separable := by
  unfold Polynomial.Separable at hp ⊢
  rw [derivativeIdentity_53]
  exact isCoprime_scaleRoots _ _ _ hr hp

theorem toFinsetEqZero {α R : Type*} [CommRing R] {l : Filter α} (P : Polynomial (α → R))
    (h : P.map (Filter.Germ.coeRingHom l) = 0) :
    ∀ᶠ x in l, P.map (Pi.evalRingHom (fun _ => R) x) = 0 := by
  have hc : ∀ n ∈ P.support, ∀ᶠ x in l, P.coeff n x = 0 := by
    intro n _
    have h1 := congrArg (fun Q => Polynomial.coeff Q n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : ((P.coeff n : α → R) : l.Germ R) = ((0 : α → R) : l.Germ R) := h1
    exact Filter.Germ.coe_eq.1 h2
  filter_upwards [(Filter.eventually_all_finset _).2 hc] with x hx
  ext n
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply, Polynomial.coeff_zero]
  by_cases hn : n ∈ P.support
  · exact hx n hn
  · rw [Polynomial.notMem_support_iff.1 hn]
    rfl

theorem tMemB {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)
    (hs : O.valuation (s : K) < 1) (c : K) (n : ℤ) (hc : O.valuation c = O.valuation (s ^ n : Kˣ))
    (k : ℕ) (hk : 0 ≤ n + k) : c * (s : K) ^ k ∈ O := by
  have hNeInProof : O.valuation (s : K) ≠ 0 := (Valuation.ne_zero_iff _).2 s.ne_zero
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, hc, Units.val_zpow_eq_zpow_val,
    map_zpow₀, map_pow, ← zpow_natCast, ← zpow_add₀ hNeInProof]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hj, zpow_natCast]
  exact pow_le_one₀ zero_le hs.le

end equivOfMinpolyInProof

namespace equivOfMinpolyInProof

open Polynomial

theorem rangeEqIdeal : ArithmeticGenusCondition_28 := by
  intro _ filterInProof_8 arithmeticCondition_7 G L _ _ hfin
  obtain ⟨-, hs1, hordImpl, hpowImpl, -⟩ := arithmeticCondition_7 G
  let pb := Field.powerBasisOfFiniteOfSeparable G.K L
  have hint : IsIntegral G.K pb.gen := pb.isIntegral_gen
  set p := minpoly G.K pb.gen with hp
  have hpmImpl : p.Monic := minpoly.monic hint
  have hSeparableEqIsSeparable : p.Separable := Algebra.IsSeparable.isSeparable G.K pb.gen
  set d := p.natDegree with hdd
  have hd : 0 < d := minpoly.natDegree_pos hint
  have hex : ∀ i, ∃ n : ℤ, p.coeff i = 0 ∨
      G.O.valuation (p.coeff i) = G.O.valuation (G.s ^ n : G.Kˣ) := by
    intro i
    by_cases h : p.coeff i = 0
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨n, hn⟩ := hordImpl _ h
      exact ⟨n, Or.inr hn⟩
  choose n hn using hex
  set M := ∑ i ∈ Finset.range d, (-(n i)).toNat with hM
  set r : G.K := (G.s : G.K) ^ M with hr
  have hrUImpl : IsUnit r := by rw [hr]; exact G.s.isUnit.pow M
  set q := p.scaleRoots r with hq
  have hqm : q.Monic := (monic_scaleRoots_iff r).2 hpmImpl
  have hNatDegreeStrictBound : q.natDegree = d := natDegree_scaleRoots p r
  have hSeparableIdentity : q.Separable := scaleRootsSeparable hSeparableEqIsSeparable hrUImpl
  have hcoefImpl : ∀ i : ℕ, i < d → q.coeff i ∈ G.O := by
    intro i hi
    rw [hq, coeff_scaleRoots, hr, ← pow_mul]
    rcases hn i with h0 | hvImpl
    · rw [h0, zero_mul]; exact G.O.zero_mem
    · apply tMemB G.O G.s hs1 _ (n i) hvImpl
      have h1 : (-(n i)).toNat ≤ M :=
        Finset.single_le_sum (f := fun j => (-(n j)).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
      have h2 : M ≤ M * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : ((-(n i)).toNat : ℤ) ≤ ((M * (p.natDegree - i) : ℕ) : ℤ) := by
        exact_mod_cast h1.trans h2
      omega
  choose f hf using fun i : Fin d => (G.mem _).1 (hcoefImpl i i.2)
  let b : ℂ → Fin d → ℂ := fun s i => f i s
  have hb : AnalyticAt ℂ b 0 := AnalyticAt.pi fun i => (hf i).1
  have hQEqCoeff : q = X ^ d + ∑ i : Fin d, C (q.coeff i) * X ^ (i : ℕ) := by
    conv_lhs => rw [hqm.as_sum, hNatDegreeStrictBound]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i) d]
  set cr := Filter.Germ.coeRingHom (R := ℂ) (𝓝[≠] (0 : ℂ)) with hcrImpl
  let Q : Polynomial (ℂ → ℂ) := X ^ d + ∑ i : Fin d, C (f i) * X ^ (i : ℕ)
  have hQ : Q.map cr = q.map G.ι := by
    rw [hQEqCoeff]
    simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).2]
    rfl
  have hQs : ∀ s, Q.map (Pi.evalRingHom (fun _ => ℂ) s) = Arithmetic.MilnorWood.orderEqLeadingCoeff (b s) := by
    intro s
    simp [Q, b, Arithmetic.MilnorWood.orderEqLeadingCoeff, Polynomial.map_sum]
  have hsep : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (Arithmetic.MilnorWood.orderEqLeadingCoeff (b s)).Separable := by
    obtain ⟨u, v, huv⟩ := hSeparableIdentity
    have hsurj : Function.Surjective cr := fun g => Filter.Germ.inductionOn g fun h => ⟨h, rfl⟩
    obtain ⟨U, hU⟩ := Polynomial.map_surjective cr hsurj (u.map G.ι)
    obtain ⟨V, hV⟩ := Polynomial.map_surjective cr hsurj (v.map G.ι)
    have h0 : (U * Q + V * derivative Q - 1).map cr = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hU, hV, hQ, Polynomial.map_one, derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one, sub_self]
    filter_upwards [toFinsetEqZero _ h0] with s hs
    refine ⟨U.map (Pi.evalRingHom _ s), V.map (Pi.evalRingHom _ s), ?_⟩
    rw [← hQs, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
    rw [Polynomial.map_sub, Polynomial.map_one, sub_eq_zero] at hs
    exact hs
  obtain ⟨N, y, hN, hy, logHeightLeFinrank⟩ := filterInProof_8 d b hb hsep
  let Y : ℂ → ℂ := fun s => y s ⟨0, hd⟩
  have hY : AnalyticAt ℂ Y 0 := (analyticAt_pi_iff (f := fun i s => y s i)).1 hy ⟨0, hd⟩
  obtain ⟨γ, hγ⟩ := (G.range Y).2 hY.meromorphicAt
  obtain ⟨htlInProof, hAlgebraMapMemIdentity, -⟩ := hpowImpl N hN
  have oneLeExpExp : q.eval₂ htlInProof γ = 0 := by
    apply G.ι.injective
    rw [map_zero]
    have hCardIdentity_10 : ∀ i : Fin d, G.ι (htlInProof (q.coeff i)) = cr (fun s => f i (s ^ N)) :=
      fun i => hAlgebraMapMemIdentity _ _ (hf i).2
    have hγ' : G.ι γ = cr Y := hγ
    calc G.ι (q.eval₂ htlInProof γ)
        = cr (Y ^ d + ∑ i : Fin d, (fun s => f i (s ^ N)) * Y ^ (i : ℕ)) := by
          conv_lhs => rw [hQEqCoeff]
          simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_add,
            map_pow, map_sum, map_mul, hγ', hCardIdentity_10]
      _ = cr 0 := by
          apply Filter.Germ.coe_eq.2
          filter_upwards [nhdsWithin_le_nhds logHeightLeFinrank] with s hs
          have he := congrArg (Polynomial.eval (Y s)) hs
          rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [Y])] at he
          simpa [Arithmetic.MilnorWood.orderEqLeadingCoeff, eval_finsetSum, b, Finset.sum_apply] using he
      _ = 0 := map_zero cr
  have hAevalEqAlgebraMap_5 : htlInProof r ≠ 0 := (map_ne_zero htlInProof).2 hrUImpl.ne_zero
  set x := γ / htlInProof r with hx
  have hpx : p.eval₂ htlInProof x = 0 := by
    have h := scaleRoots_eval₂_mul (p := p) htlInProof x r
    rw [hx, mul_div_cancel₀ _ hAevalEqAlgebraMap_5, ← hq, oneLeExpExp] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ hAevalEqAlgebraMap_5)
  have hp0 : p ≠ 0 := hpmImpl.ne_zero
  have hminImpl : minpoly G.K pb.gen = minpoly G.K (AdjoinRoot.powerBasis hp0).gen :=
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic hpmImpl).symm
  let mvPolynomialInProof_1027 : L →+* G.K :=
    (AdjoinRoot.lift htlInProof x hpx).comp (pb.equivOfMinpoly (AdjoinRoot.powerBasis hp0) hminImpl).toRingHom
  have hIntermediateFieldIdentity_4 : ∀ a, mvPolynomialInProof_1027 (algebraMap G.K L a) = htlInProof a := by
    intro a
    show AdjoinRoot.lift htlInProof x hpx ((pb.equivOfMinpoly _ hminImpl) (algebraMap G.K L a)) = htlInProof a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  refine ⟨N, hN, mvPolynomialInProof_1027, fun a g hg => ?_⟩
  show G.ι (mvPolynomialInProof_1027 (algebraMap G.K L a)) = _
  rw [hIntermediateFieldIdentity_4]
  exact hAlgebraMapMemIdentity a g hg

end equivOfMinpolyInProof

theorem equivOfMinpolyInProof : ArithmeticGenusCondition_28 := by
  exact equivOfMinpolyInProof.rangeEqIdeal

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
