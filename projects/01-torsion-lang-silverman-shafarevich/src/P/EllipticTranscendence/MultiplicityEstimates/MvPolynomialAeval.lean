import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition
import P.EllipticTranscendence.MultiplicityEstimates.MulMemOfReal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z Filter Topology

noncomputable section

theorem latticeCountable_2 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem oneLtRank : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem isPreconnectedLattice_2 (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((latticeCountable_2 L).isConnected_compl_of_one_lt_rank oneLtRank).isPreconnected

theorem isOpenLattice_3 (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem hasDerivAtPeriodPair (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((isOpenLattice_3 L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem latticeEqC (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have hordImpl := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun hValuePos_33 => hw ⟨hValuePos_33, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at hordImpl
  revert hordImpl
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem hasDerivAtPeriodPair_4 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := isOpenLattice_3 L
  have hdd : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have hkeyImpl : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (hdd u hu).pow 2
      have h2 := hasDerivAtPeriodPair L hu
      have h3 := ((h2.pow 3).const_mul 4).sub (h2.const_mul L.g₂) |>.sub_const L.g₃
      exact (h1.sub h3).congr_deriv (by ring)
    have hF0 : (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hu] with x hx
      rw [PeriodPair.derivWeierstrassP_sq L x hx]
      ring
    have := hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hF0)
    simp only [h]
    linear_combination this / 2
  have han : AnalyticOnNhd ℂ (PeriodPair.derivWeierstrassP L) U :=
    L.analyticOnNhd_derivWeierstrassP
  have hContDiffOnIdentity : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (hasDerivAtPeriodPair L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have listHeightLog : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra hNeInProof
    have logHeightLeFinrank : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(hContDiffOnIdentity u hu).eventually_ne hNeInProof, hUo.mem_nhds hu] with x hx hxU
      have := hkeyImpl x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnectedLattice_2 L) hu logHeightLeFinrank
    apply latticeEqC L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (isPreconnectedLattice_2 L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := hdd w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (listHeightLog w hw)
  rwa [e] at this

theorem polynomialEqPow_6 (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (lIdentity L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [lIdentity, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem hasDerivAtGtMvPolynomial_5 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : LatticeCondition_5 Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.maxLeRange (z + s • v) k)
      (MvPolynomial.aeval (Λ.maxLeRange (z + t • v)) (Λ.natDegreeBound v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.detEqFromCols i).lattice := by simpa using ht i
    have hinImpl : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((hasDerivAtPeriodPair _ hi).comp t hinImpl).sub_const   (arrIdentity l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = nodeInProof i := rfl
    rw [e, mulIdentity_247, show (fun s : ℂ => Λ.maxLeRange (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.inlEqValueNonpos i (z i + s * v i) from funext fun s => by rw [castAddIdentity]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, eisensteinSeriesUpperHalfPlane, MvPolynomial.aeval_X, natAddIdentity_3, PeriodPairMatrixPrimData.derivWeierstrassPInProof, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.detEqFromCols i).lattice := by simpa using ht i
    have hinImpl : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((hasDerivAtPeriodPair_4 _ hi).comp t hinImpl).div_const   2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = eisensteinSeriesUpperHalfPlane i := rfl
    rw [e, polynomialIdentity_39, show (fun s : ℂ => Λ.maxLeRange (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.derivWeierstrassPInProof i (z i + s * v i) from funext fun s => by rw [natAddIdentity_3]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply,  nodeInProof, MvPolynomial.aeval_X, castAddIdentity,
      PeriodPairMatrixPrimData.inlEqValueNonpos, PeriodPairMatrixPrimData.traceEqZero, Polynomial.coe_aeval_eq_eval, polynomialEqPow_6, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem hasDerivAtGtMvPolynomial {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : LatticeCondition_5 Λ (z + t • v))
    (b : addSubmonoidInProof) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.maxLeRange (z + s • v)) b)
      (MvPolynomial.aeval (Λ.maxLeRange (z + t • v)) (Λ.natDegreeBound v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.natDegreeBound v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := hasDerivAtGtMvPolynomial_5 Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def mvPolynomialAeval_70 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) (b : addSubmonoidInProof) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.maxLeRange (z + s • v)) b

theorem isOpenLatticeCondition {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | LatticeCondition_5 Λ (z + s • v)} := by
  have e : {s : ℂ | LatticeCondition_5 Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.detEqFromCols i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [LatticeCondition_5]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (isOpenLattice_3 (Λ.detEqFromCols i)).preimage (by fun_prop)

theorem isPreconnectedLatticeCondition {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) (hz : LatticeCondition_5 Λ z) :
    IsPreconnected {s : ℂ | LatticeCondition_5 Λ (z + s • v)} := by
  have hs : {s : ℂ | LatticeCondition_5 Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.detEqFromCols i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ LatticeCondition_5 Λ (z + s • v) := hs
    simp only [LatticeCondition_5, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases hviImpl : v i = 0
    · exact absurd (by simpa [hviImpl] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self hviImpl, mul_one]
  have hc := (Set.countable_iUnion fun i => (latticeCountable_2 (Λ.detEqFromCols i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank oneLtRank).isPreconnected

theorem hasDerivAtInProof_8 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) (b : addSubmonoidInProof) (s : ℂ)
    (hs : s ∈ {s : ℂ | LatticeCondition_5 Λ (z + s • v)}) :
    HasDerivAt (mvPolynomialAeval_70 Λ z v b) (mvPolynomialAeval_70 Λ z v (Λ.natDegreeBound v b) s) s :=
  hasDerivAtGtMvPolynomial Λ z v s hs b

theorem eqOnIteratedDeriv {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) (b : addSubmonoidInProof) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (mvPolynomialAeval_70 Λ z v b)) (mvPolynomialAeval_70 Λ z v ((Λ.natDegreeBound v)^[n] b))
      {s : ℂ | LatticeCondition_5 Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have logHeightLeFinrank : iteratedDeriv n (mvPolynomialAeval_70 Λ z v b) =ᶠ[𝓝 s] mvPolynomialAeval_70 Λ z v ((Λ.natDegreeBound v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((isOpenLatticeCondition Λ z v).mem_nhds hs) ih
    rw [logHeightLeFinrank.deriv_eq]
    exact (hasDerivAtInProof_8 Λ z v _ s hs).deriv

theorem powMemP {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (p : Ideal addSubmonoidInProof) (v : Fin 4 → ℂ) (hvImpl : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.natDegreeBound v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact hvImpl _ (ih b hb)

theorem latticeInfinite {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (i : Fin 4) :
    (Λ.inlEqValueNonpos i '' ((Λ.detEqFromCols i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.inlEqValueNonpos i) ((Λ.detEqFromCols i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((hasDerivAtPeriodPair (Λ.detEqFromCols i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (isPreconnectedLattice_2 (Λ.detEqFromCols i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply latticeEqC (Λ.detEqFromCols i) (PeriodPair.weierstrassP (Λ.detEqFromCols i) ((Λ.detEqFromCols i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.detEqFromCols i).ω₁ / 2, (Λ.detEqFromCols i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [PeriodPairMatrixPrimData.inlEqValueNonpos] using h

end

end IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory IsogenyEstimates.TranscendenceMethod.Z Filter Topology

theorem derivWeierstrassPInProof_4 : IsogenyEstimates.TranscendenceMethod.Z.AddSubmonoidLatticeCondition := by
  intro l Λ z v t b ht
  exact hasDerivAtGtMvPolynomial Λ z v t ht b

theorem latticeConditionZeroSmul : IsogenyEstimates.TranscendenceMethod.Z.IdealAddSubmonoidCondition_2 := by
  intro l Λ p z v hz hvImpl hzvImpl
  refine ⟨hzvImpl, fun b hb => ?_⟩
  have hUo := isOpenLatticeCondition Λ z v
  have hUc := isPreconnectedLatticeCondition Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | LatticeCondition_5 Λ (z + s • v)} := by
    show LatticeCondition_5 Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | LatticeCondition_5 Λ (z + s • v)} := by
    show LatticeCondition_5 Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact hzvImpl
  have han : AnalyticOnNhd ℂ (mvPolynomialAeval_70 Λ z v b) {s : ℂ | LatticeCondition_5 Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (hasDerivAtInProof_8 Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have logHeightLeFinrank : mvPolynomialAeval_70 Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (mvPolynomialAeval_70 Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [eqOnIteratedDeriv Λ z v b i h0]
      have := hz.2 _ (powMemP Λ p v hvImpl i b hb)
      simpa [mvPolynomialAeval_70] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 logHeightLeFinrank h1
  simpa [mvPolynomialAeval_70] using h

theorem latticeConditionMvPolynomial : IsogenyEstimates.TranscendenceMethod.Z.IdealAddSubmonoidCondition_4 := by
  intro l Λ p F hF hFNotMemP hNeInProof htop
  obtain ⟨z0, hz0Impl⟩ := hNeInProof
  have hallImpl : ∀ w : Fin 4 → ℂ, LatticeCondition_5 Λ w → MvPolynomial.eval (fun i => Λ.inlEqValueNonpos i (w i)) F = 0 := by
    intro w hw
    have hvImpl : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := latticeConditionZeroSmul l Λ p z0 (w - z0) hz0Impl hvImpl (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ hFNotMemP
    rw [mvPolynomialAddSubmonoid, MvPolynomial.aeval_rename,
      show (Λ.maxLeRange w ∘ Fin.castAdd 4) = fun i => Λ.inlEqValueNonpos i (w i) from funext fun i => castAddIdentity Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (latticeInfinite Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.inlEqValueNonpos i (w i) from funext fun i => (hwx i).symm]
  exact hallImpl w hw

end IsogenyEstimates.TranscendenceMethod
