import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeSupportCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.WittVectorTeichmuller2
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def mvPolynomialInProof_29 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem monotoneMvPolynomial_2 {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hm : Monotone Φ.F) : Monotone (mvPolynomialInProof_29 (σ := σ)
    Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem mvPolynomialWittVector_9 {p : ℕ} [Fact p.Prime] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {γ : ℤ} {m : ℕ} {a : WittVector p
    S}
    (ha : WittVectorDegrees.AnalyticAtCondition Φ γ m a) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (σ := σ) Φ) γ m (WittVector.map (C : S →+*
        MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem finsuppIdentity_60 {N m : ℕ} (j₁ j₂ : Fin N) (I : ProjectiveVarietiesCondition fun _ : Fin 2 => m +
    1) :
    asIdealEqP p 1 (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) = asIdealEqP p 1 I := by
  unfold asIdealEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by
      simp [add_smul])]
  rfl

private theorem depBound_9 {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤
    γ') : submoduleDep p dep K 1 γ ≤ submoduleDep p dep K 1 γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem depBound_7 {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    submoduleDep p dep K 1 γ * submoduleDep p dep K 1 γ' ≤ submoduleDep p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb

private theorem aevalIsHomogeneous_3 {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh :
    h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have hdegImpl : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d
        i))
  rw [zero_add, hdegImpl] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section wittVector_134
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem grpOverEqAeval {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : Pt p ι S) (h :
    MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (grpOver p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^
        p ^ m) h := by
  rw [grpOver, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι
      => m + 1) := by
    simp [aevalIdentity]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) u _)

private theorem coeffIdentity_180 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c
    : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b *
        c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
      rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end wittVector_134

def PrimeCharPCondition_104 : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : idealMvPowerSeries K fun _ : Fin 2 => m + 1) (γ : ℝ), Q ≠ 0 → Q ∈ submoduleDep_2 p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ grpOver p _ K h ∈ idealDep p (4 * m + 3) Q

theorem monotoneDep_5 (hNormLeMul : PrimeCharPCondition_104) (hC : PrimeInfiniteCondition_5) (hR : PrimeCharPCondition_127) (hE :
    PrimeSupportCondition_7) (hI :
    PrimeSupportCondition_6) : PrimeCharPCondition_85 := by
  intro p _ K _ _ _ ι _ _ N m DsImpl y hN hy hp P₀ γ hP0 hPMemSubmoduleDep_2 hγ nonUnitalSubalgebra hNN j₁ j₂ hj
  have hPolynomialIdentity_12 : Monotone (depInProof_4 p (fun _ : ι => m + 1) K (m + 1)
      Finset.univ).F := SigDepTheory.monotoneDep
  obtain ⟨huni, hWittVector_26, hEqInProof_34, mulLeAdd⟩ := hR p K ι N m y hN hy
  choose! c hCIdentity_3 wittVector_130 hc0 using fun j (h : j ≠ j₁) => mulLeAdd j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := wittVector_44 p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set elimAlgebraMap_8 := wittVector_17 p (m + 1) ξ with hAlgOfSizeGt
  let s : Fin N → WittVector p (MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries K fun _ : ι => m +
      1)) :=
    aevalIdentity p (fun _ : Fin N => m + 1) (idealMvPowerSeries K fun _ : ι => m + 1)
  let univFilter_72 := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let maxInProof_6 : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries K fun _ : ι => m +
          1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries K fun _ : ι =>
      m + 1)) :=
    fun b => maxInProof_6 (c j₂ b) + ∑ j ∈ univFilter_72, maxInProof_6 elimAlgebraMap_8 * s j * maxInProof_6 (c j b)
  let z := mvPolynomialInProof_229 p K (elimInr fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = maxInProof_6 (∑ b, c j₂ b * aevalIdentity p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ univFilter_72, maxInProof_6 elimAlgebraMap_8 * s j * maxInProof_6 (∑ b, c j b * aevalIdentity p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, mvPolynomialInProof_229, a, maxInProof_6, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hJNeMemFilter : ∀ j ∈ univFilter_72, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have hMaxIdentity_36 : z j₂ = maxInProof_6 ξ := by
    rw [hz, wittVector_130 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j hFormallyUnramified => ?_, add_zero]
    rw [wittVector_130 j (hJNeMemFilter j hFormallyUnramified).1 j₂ hj.symm, if_neg (Ne.symm (hJNeMemFilter j hFormallyUnramified).2), map_zero, mul_zero]
  have hzo : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = maxInProof_6 (ξ * elimAlgebraMap_8) * s i := by
    intro i hi1 hi2Impl
    rw [hz, wittVector_130 j₂ hj.symm i hi1, if_neg hi2Impl, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [wittVector_130 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j hFormallyUnramified hji
      rw [wittVector_130 j (hJNeMemFilter j hFormallyUnramified).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro wittVector_120
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hi2Impl⟩) wittVector_120
  have hs : ∀ v : elimInr (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, aevalIdentity, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have hzcImpl : ∀ v : elimInr (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [hzo _ h1 h2]
    simp only [maxInProof_6]
    rw [coeffIdentity_180 (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        WittVectorDegrees.wittVectorEqCoeff, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (wittVectorTeichmuller_3 p _ (m + 1) ξ j hj)
  have hmC : ∀ x, WittVector.map constantCoeff (maxInProof_6 x) = x := by
    intro x
    ext n
    simp [maxInProof_6, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, aevalIdentity, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := idealMvPowerSeries K fun _ : ι => m + 1) _
    · exact map_zero _
  have hWittVectorEqAevalIdentity : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * aevalIdentity p (fun _ : ι => m + 1) K (y
      b j₁) := by
    rw [hz, map_add, hmC, map_sum]
    simp only [map_mul, hmC, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hMulNeMulNeZero_3 := hWittVector_26 j₁
  have ht0Impl : t ∈ (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using hMulNeMulNeZero_3 0 (Nat.zero_le _)
  have hDepEqBy_3 : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 :
      ℕ) : ℤ)) m elimAlgebraMap_8 := by
    rw [hAlgOfSizeGt, wittVector_17]
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (WittVectorDegrees.AnalyticAtCondition.lamWittVector (p := p) (m := m) ht0Impl).pow (m + 1 - 1 - i)
    have hsub : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact hMulNeMulNeZero_3.add (WittVectorDegrees.AnalyticAtCondition.lamWittVector ht0Impl).existsCharZeroIsAlgClosed
    have h2 := hsub.existsCharZeroIsAlgClosed.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).of_eqImpl (by rw [← add_mul, ← Nat.cast_add, e])
  have hsIImpl : ∀ j, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (σ := elimInr fun _ : Fin N => m + 1)
      (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : elimInr fun _ : Fin N => m + 1) (β : ProjectiveVarietiesCondition fun _ : Fin N => m + 1),
        (X v : MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries K fun _ : ι => m + 1)).coeff β ∈
          (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, aevalIdentity, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (σ := elimInr fun _ : Fin N => m + 1)
      (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a
          b) := by
    intro b
    have hm' := monotoneMvPolynomial_2 (σ := elimInr fun _ : Fin N => m + 1) hPolynomialIdentity_12
    refine WittVectorDegrees.AnalyticAtCondition.add ?_ (WittVectorDegrees.AnalyticAtCondition.mprInProof fun j hFormallyUnramified => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (mvPolynomialWittVector_9 (hCIdentity_3 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((mvPolynomialWittVector_9 hDepEqBy_3).mul (hsIImpl j)).mul (mvPolynomialWittVector_9 (hCIdentity_3 j (hJNeMemFilter j hFormallyUnramified).1 b))).of_eqImpl (by
        push_cast; ring)
  obtain ⟨hByIdentity_12, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, hWittVector_31, hWittVector_30, hPb⟩ := hex hP0
  set w := heightOneSpectrumValuation_6 m j₁ j₂ p b₀ with hw
  set PbImpl := coeffTwo m j₁ j₂ K b₀ P₀ with coeffTwo_2
  let u : Fin 2 → WittVector p (idealMvPowerSeries K fun _ : ι => m + 1) := ![∑ b, c j₂ b * aevalIdentity p (fun _ : ι => m +
      1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : ProjectiveVarietiesCondition fun _ : Fin 2 => m + 1, asIdealEqP p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ PbImpl) ∈
        nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (idealMvPowerSeries K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ hWittVector_31 hWittVector_30 u t z (by
        simpa [u] using hWittVectorEqAevalIdentity)
      (by simpa [u, maxInProof_6] using hMaxIdentity_36) hzcImpl I₂
    rw [← hw, ← coeffTwo_2] at key
    rw [← key]
    refine hC p K ι N m y _ γ nonUnitalSubalgebra ?_ ?_ (elimInr fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := depMembership_10 (ω := 1) (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I₂) hPMemSubmoduleDep_2
      refine depIffSupport.2 fun a' ha' => ?_
      rw [depIffSupport_2.1 h1 a' ha']
      have := degreeNonneg (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain
          (elimInr_15 m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [finsuppIdentity_60]; exact hI₂)
  have hγ' := hByIdentity_12 b₀ γ hWittVector_31 hPMemSubmoduleDep_2
  rw [← hw, ← coeffTwo_2] at hγ'
  have hValueEqZero_17 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := hValueEqZero_17.ne'
  have hAddEqBy_3 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← depIffSupport_2.1 hγ' a' ha']
    exact degreeNonneg (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, hWittVector_28, hδ₀, hWittVector_29⟩ :=
    hNormLeMul m DsImpl p ((Nat.le_add_right _ _).trans_lt hp) K PbImpl _ hPb hγ' (by linarith)
  have hgr := rMemSubmodule hγ' (grpOverMemSubmoduleDep (fun _ => Nat.le_add_left 1 m) hWittVector_28) hWittVector_29
  have hu : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u
      l) := by
    intro l
    fin_cases l
    · show WittVectorDegrees.AnalyticAtCondition _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * aevalIdentity p (fun _ : ι => m + 1) K (y b j₁))
      exact WittVectorDegrees.AnalyticAtCondition.mprInProof fun b _ => ((hCIdentity_3 j₂ hj.symm b).mul (huni _)).of_eqImpl
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show WittVectorDegrees.AnalyticAtCondition _ ((N : ℕ) : ℤ) m ξ
      exact hMulNeMulNeZero_3.mono hPolynomialIdentity_12 (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have hmainImpl : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 => m + 1)
      K h₀) ∈
      nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : ProjectiveVarietiesCondition fun _ : Fin 2 => m + 1, asIdealEqP p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ submoduleDep p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I PbImpl * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m
            + 1) u).toLinearMap)
          (nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ PbImpl * A) ∈
        nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ submoduleDep p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀
          : ℝ)) :=
        SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (depBound_7 _ _ hb)) h3
    exact hsub hgr
  have logHeightLeFinrank : ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j₂), grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y
          j₁)] h₀ := by
    rw [grpOverEqAeval]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * aevalIdentity p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j₂)
      rw [hc0 j₂ hj.symm, hEqInProof_34 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j₁)
      rw [hEqInProof_34 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have hmodImpl := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with detFinThree_13
  have hDerivativeEqPos : w ≤ DsImpl * p ^ m := by
    have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hValueEqZero_17 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ DsImpl := by linarith
    rw [div_le_iff₀ hpmImpl] at h1
    exact_mod_cast h1
  have hPowEqMulLeMulLeft_2 : (m + 1) * w ≤ (m + 1) * (DsImpl * p ^ m) := Nat.mul_le_mul_left _ hDerivativeEqPos
  have hE1 : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * DsImpl := by
    have e : p ^ m * ((m + 1) * DsImpl + 1) = (m + 1) * (DsImpl * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * DsImpl + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmodImpl
      generalize p ^ m * E = MulIdentityMvPolynomialCondition at hdm ⊢
      generalize (m + 1) * (DsImpl * p ^ m) = Y at hPowEqMulLeMulLeft_2 ⊢
      generalize (m + 1) * w = X at hdm hPowEqMulLeMulLeft_2
      generalize p ^ m = P at hdm hmodImpl hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmodImpl
      generalize p ^ m * E = MulIdentityMvPolynomialCondition at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hmodImpl hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmodImpl
      generalize p ^ m * E = MulIdentityMvPolynomialCondition at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hmodImpl hP ⊢
      omega
  obtain ⟨hE1, hE2Impl, hMap_3⟩ := hE1
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin
      2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (aevalIsHomogeneous_3 hWittVector_28 _ fun i =>
      ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold explicitBounds_39
    generalize (DsImpl + 2 * m + 4) ^ (4 * m + 2) = B at hδ₀ ⊢
    generalize (m + 1) * DsImpl = matrixInProof_3 at hMap_3 ⊢
    omega
  · have e3Impl : ∀ H : MvPolynomial (Fin 2) K, grpOver p (fun _ : ι => m + 1) K (aeval ![mvPolynomialInProof_38 K y j₁, mvPolynomialInProof_38
      K y j₂] H) =
        aeval ![grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j₁), grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y
            j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have e4 : aeval ![grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j₁), grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38
        K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j₂), grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y
            j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [e3Impl, map_mul, map_pow, aeval_X, e4, ← logHeightLeFinrank]
    simp only [Matrix.cons_val_zero]
    rw [hEqInProof_34 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel hE1, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have htrImpl : t ^ r ∈ submoduleDep p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ)
        ^ (m + 1))) := by
      have h1 := SigDepTheory.qMemSubmoduleDep_4 (fun _ => le_rfl) ht0Impl
      rw [SigDepTheory.univEqOne, Int.cast_natCast] at h1
      exact powMemDep h1 _
    have hdegImpl : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (explicitBounds_38 N m DsImpl : ℝ) := by
      have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hValueEqZero_17 m
      have hrrImpl : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r /
            (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one hpmImpl]
          exact_mod_cast hE2Impl.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have transcendentalZMod : (m + 1) * (N - 1) * DsImpl + N * explicitBounds_39 m DsImpl + (N -
          1) ≤ explicitBounds_38 N m DsImpl := by
        unfold explicitBounds_38
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _
            ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have h6Impl : (m + 1) * (N - 1) * DsImpl ≤ 4 * N * (m + 1) * DsImpl := Nat.mul_le_mul_right _ h2
        have h7 : N * explicitBounds_39 m DsImpl ≤ 4 * N * (m +
            1) * explicitBounds_39 m DsImpl := Nat.mul_le_mul_right _ h3
        have h8Impl : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (explicitBounds_39 m DsImpl + DsImpl + 1) =
            4 * N * (m + 1) * explicitBounds_39 m DsImpl + 4 * N * (m + 1) * DsImpl + 4 * N * (m +
                1) := by ring
        rw [e]
        linarith
      have hAddEqBy_61 : ((((m + 1) * (N - 1) * DsImpl + N * explicitBounds_39 m DsImpl + (N - 1) : ℕ)) :
          ℝ) ≤ explicitBounds_38 N m DsImpl := by
        exact_mod_cast transcendentalZMod
      have hcomapInProof_2 : (δ₀ : ℝ) ≤ explicitBounds_39 m DsImpl := by
        have : δ₀ ≤ explicitBounds_39 m DsImpl := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have hSBound_12 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * DsImpl :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have hNatDegreeBound_2 : (N : ℝ) * δ₀ ≤ N * explicitBounds_39 m DsImpl := mul_le_mul_of_nonneg_left hcomapInProof_2 (by
          positivity)
      push_cast at hAddEqBy_61 hSBound_12 ⊢
      linarith
    have hle : nonUnitalSubalgebra * (submoduleDep p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) *
        δ₀) *
        submoduleDep p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (explicitBounds_38 N m DsImpl : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((depBound_7 _ _).trans
          (depBound_9 hdegImpl)) hb)
    have h4 := Submodule.mul_mem_mul hmainImpl htrImpl
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 =>
        m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 => m + 1) K
          h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end ExplicitBounds.SubspaceTheorem
