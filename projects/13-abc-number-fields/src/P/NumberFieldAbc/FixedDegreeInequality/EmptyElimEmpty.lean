import P.NumberFieldAbc.FixedDegreeInequality.SupportFilter
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax
import P.NumberFieldAbc.FixedDegreeInequality.Chart
import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)
open ArithmeticFixedDegreeCondition

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma unfoldMapAddEq (a b : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1) :
    asIdealEqP p (1 : Fin 1 → ℝ) (a + b) = asIdealEqP p (1 : Fin 1 → ℝ) a + asIdealEqP p (1 : Fin 1 → ℝ) b := by
  unfold asIdealEqP
  exact map_add _ _ _

private lemma coeffMemMul {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : idealMvPowerSeries S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))

omit [Fact p.Prime] in
private lemma coeffMemDep_2 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : idealMvPowerSeries S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, asIdealEqP p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, asIdealEqP p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J hJImpl
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using hJImpl)
    have h1Impl : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb h1Impl
  | succ c ih =>
    intro J hJImpl
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have haddImpl : asIdealEqP p (1 : Fin 1 → ℝ) J = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by
      rw [← hq]; exact unfoldMapAddEq _ _
    by_cases hChartEqIdeal : asIdealEqP p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ hChartEqIdeal)
        (coeffMemMul N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : asIdealEqP p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at hJImpl ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm

private lemma addBound_251 (bGt : MonotoneConditionCondition) (m d e : ℕ)
    (he : e ≤ existsLogCard (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ existsLogCard (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := bGt (m + 2)
  obtain ⟨hitImpl, -, hsum, -⟩ := hG _ hF
  unfold existsLogCard at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := arithmeticInProof (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := hitImpl 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ arithmeticInProof (m + 2) d
    unfold arithmeticInProof
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := hitImpl _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := hitImpl _ 81 d d (by norm_num) le_rfl
  have h6Impl : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := h6Impl
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5

private lemma powMemMul_12 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring

private lemma mulMemAdd_17 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1

theorem spanBGt : ArithmeticFixedDegreeCondition := by
  intro span bGt elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := addBound_251 bGt m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ hdegImpl hlowImpl
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (mapDomainInProof_2 (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, hLogIdentity_17⟩ : ∃ α, α = filterInProof_20 l b₀ := ⟨_, rfl⟩
  have hFinsuppIdentity_2 : Finsupp.weight (mapDomainInProof_2 (p := p) l) α =
      Finsupp.weight (mapDomainInProof_2 (p := p) l) b₀ := by
    have h := finsuppEqB l b₀
    rw [← hLogIdentity_17] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (mapDomainInProof_2 (p := p) l)
        (Finsupp.mapDomain (elimInr_7 l) (mulIdentity_44 l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [mapDomainInProof_2, elimInr_7]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (mapDomainInProof_2 (p := p) l) b ≤
      Finsupp.weight (mapDomainInProof_2 (p := p) l) α := fun b hb => hFinsuppIdentity_2 ▸ hmax b hb
  have hElimInrGtAdd : ∀ v : elimInr (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v hvImpl
    simp [hLogIdentity_17, filterInProof_20, hvImpl]
  obtain ⟨f, hfdefImpl⟩ : ∃ f, f = supportFilter_3 l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [hfdefImpl, hLogIdentity_17]; exact supportFilterNeZero l Q hb₀
  have hPowEqHfdef : ∀ a ∈ f.support, mapDomainEqDegree p a 0 ≤ d * p ^ m := hfdefImpl ▸ powBoundInProof_340 l α Q hdegImpl
  have hfdegImpl : ∀ a ∈ f.support, asIdealEqP p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [PrimeCharPCondition_7.depIdentity, Fin.sum_univ_one, div_le_iff₀ hpmImpl]
    exact_mod_cast hPowEqHfdef a ha
  have hSubmoduleDepIdentity : ∀ n : ℕ, f ^ n ∈ submoduleDep p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine depIffSupport.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [asIdealEqP]
    | succ n ih =>
      rw [pow_succ]
      have := mulMemDep ih (depIffSupport.2 hfdegImpl)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, listHeightLog, hTotalDegreeIdentity, hEqInProof_34, hJA⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using hSubmoduleDepIdentity (4 * (m + 1)))
  obtain ⟨y, hydef⟩ : ∃ y : Pt p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, ratFunc_83⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨hMonotoneIdentity, hHahnSeriesIdentity, hSpan_4, hGenEqTop_2, -, -, -, hSpan⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, hSpan_2, -, -, -, hSpan_3⟩ := span p K (m + 1) ι S x
  obtain ⟨evalEqSuccAbove, hWittVector_27⟩ : ∃ evalEqSuccAbove : Unit → WittVector p S,
      evalEqSuccAbove = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨hPowEqPowLePowRight_66, coefficientNormInProof, hCoefficientNormSpan_2, hCoefficientNormSpan, -, -, -, -⟩ := span p K (m + 1) Unit S evalEqSuccAbove
  have hYX : ∀ k : ℝ, submoduleInProof_17 p K (m + 1) y k ≤ submoduleInProof_17 p K (m + 1) x k := by
    intro k
    have := hSpan_3 (Fin 1) y 1 k (fun _ => by simpa [hydef] using hSpan_2 l)
    simpa using this
  have hTY : ∀ k : ℝ, submoduleInProof_17 p K (m + 1) evalEqSuccAbove k ≤ submoduleInProof_17 p K (m + 1) y k := by
    intro k
    have := hSpan Unit evalEqSuccAbove 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [hWittVector_27, WittVector.teichmuller_coeff_zero]
        simpa [hydef] using hGenEqTop_2 0 0 (Nat.succ_pos m)
      · simp only [hWittVector_27, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have hzT : ∀ k : ℕ, z ^ k ∈ submoduleInProof_17 p K (m + 1) evalEqSuccAbove k := by
    intro k
    have h0 := hCoefficientNormSpan () 0 (Nat.succ_pos m)
    have e0 : (evalEqSuccAbove ()).coeff 0 = (x l).coeff 0 := by rw [hWittVector_27, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := powMemMul_12 _ coefficientNormInProof hCoefficientNormSpan_2 h0 (p ^ m * k)
    rw [ratFunc_83, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, hPdef⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => hPdef ▸ PrimeCharPCondition_7.mvPolynomialEqCoeff_2 y f I
  have hPN : ∀ I, P.coeff I ∈ submoduleInProof_17 p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, depIffSupport.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := addIdentity_12 ha
    have h1 := hPowEqHfdef b hb
    have h2 : mapDomainEqDegree p a 0 ≤ mapDomainEqDegree p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [PrimeCharPCondition_7.depIdentity, Fin.sum_univ_one, div_le_iff₀ hpmImpl]
    exact_mod_cast h2.trans h1
  have logHeightInProof_8 : ∀ I, asIdealEqP p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, hydef, hfdefImpl, finsuppWeight_7 l x Q α hα hElimInrGtAdd I, ← PrimeCharPCondition_7.mvPolynomialEqCoeff_2]
    refine hlowImpl _ ?_
    have := finsuppMapDomain_3 (p := p) l I b₀ (hdegImpl b₀ hb₀)
    rw [← hLogIdentity_17] at this
    push_cast at this ⊢
    linarith
  have hpowImpl := coeffMemDep_2 _ hMonotoneIdentity hHahnSeriesIdentity hSpan_4 𝔅 d P hPN logHeightInProof_8 (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at hpowImpl
  have hGrpOverEqAeval : ev K (fun _ : Fin 1 => m + 1) y (grpOver p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [grpOver]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, ratFunc_83]
    congr 1
    have hu := PrimeCharPCondition_7.aevalIdentityEqElimInr (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : elimInr fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, hydef]
    exact aeval_X _ _
  have cardFinset : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * submoduleInProof_17 p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← hGrpOverEqAeval, hEqInProof_34, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ submoduleInProof_17 p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (hJA i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← PrimeCharPCondition_7.mvPolynomialEqCoeff_2, hPdef, hfdefImpl, shift, shift, map_pow]
    rw [hD]
    have hJImpl := (hJA i).1
    have := mulMemAdd_17 _ hSpan_4 𝔅 hA (hpowImpl (J i) (by push_cast at hJImpl ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, hminImpl⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp listHeightLog))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have hprodImpl : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨hNeInProof, hs⟩ := Finset.mem_erase.mp hs
    have h1 := hminImpl s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      hNeInProof (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, hprodImpl, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, hprodImpl, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have hSubmoduleEqBy_13 : w₀ ∈ submoduleInProof_17 p K (m + 1) evalEqSuccAbove e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (hPowEqPowLePowRight_66 ?_ (hzT _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have hABound_7 : ∀ a b : ℝ, a ≤ b →
      𝔅 * submoduleInProof_17 p K (m + 1) y a ≤ 𝔅 * submoduleInProof_17 p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hMonotoneIdentity hab hw)
  have lenInProof_12 : ∀ n : ℕ, ∃ q ∈ submoduleInProof_17 p K (m + 1) evalEqSuccAbove (n * e : ℕ),
      ∃ β ∈ 𝔅 * submoduleInProof_17 p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using coefficientNormInProof, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, hZcLeLog_2⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have hSumUnivOne := hle s₀ hs₀
      have hk1Impl : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have hk2Impl : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine hPowEqPowLePowRight_66 ?_ (hCoefficientNormSpan_2 _ _ _ _ hSubmoduleEqBy_13 hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (hABound_7 _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have hzkImpl : z ^ k * q ∈ submoduleInProof_17 p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            hSpan_4 _ _ _ _ (hTY _ (hzT k)) (hTY _ hq)
          refine hABound_7 _ _ ?_ (mulMemAdd_17 _ hSpan_4 𝔅 hzkImpl cardFinset)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [hZcLeLog_2, hk1Impl, hk2Impl, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, hZcLeLog_2⟩ := lenInProof_12 t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [ratFunc_83, ← pow_mul, mul_comm]
  rw [hxz, hxz, hZcLeLog_2]
  obtain ⟨G, logSc⟩ : ∃ G, G = existsLogCard (m + 2) 2 d := ⟨_, rfl⟩
  rw [← logSc] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := hPowEqPowLePowRight_66 (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [hWittVector_27] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (hMonotoneIdentity ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

theorem lenHlast : SubmoduleLenCondition_2 := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have hyCImpl : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left hyCImpl : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier maximalIdealIdentity)

namespace PrimeCharPCondition_54

private theorem depBound_23 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    submoduleDep_3 p dep K 1 t ≤ submoduleDep_3 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem depBound_11 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    submoduleDep p dep K 1 k ≤ submoduleDep p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem submoduleMapMonoLe_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : Pt p κ (MatrixCoeffCarrier K n ι)) :
    maximalIdealIdentity p K n t k r ≤ maximalIdealIdentity p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (depBound_23 ht) (depBound_11 (by exact_mod_cast hk)))

end PrimeCharPCondition_54

open PrimeCharPCondition_54 in
theorem mulLeMulDepBound : PrimeCharPCondition_54 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (submoduleMapMonoLe_3 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (depBound_11 (by exact_mod_cast hk)) hQ⟩

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps

theorem wittVectorMatrix : PrimeShiftCondition_2 := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * aevalIdentity p
          (fun _ : ι => m + 1) S k) =
      Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x + aevalIdentity p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.RelativeForm

namespace NumberFieldHeightCondition_6

private noncomputable def emptyElim_2 (d : ℕ) : IsAlgClosedCharZeroCondition_2 (Fin d) 0 :=
  IsAlgClosedCharZeroCondition_2.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem iMemEmptyElim (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (emptyElim_2 d).e Finset.univ := by
  simp only [emptyElim_2, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem sizeInProof_11 (d : ℕ) : (emptyElim_2 d).CardNatAbsCondition 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [emptyElim_2, Bounded]

private theorem heightEqOne_3 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    heightImpl c = 1 := by
  simp [heightImpl]

private theorem emptyElim_7 (k : Type) [Field k] (d : ℕ) (c : (emptyElim_2 d).γ → k)
    (a : Fin d → k) : LamAevalCondition (emptyElim_2 d) c a := by
  refine ⟨fun i hi => absurd (iMemEmptyElim d i) hi, fun v hvImpl _ => funext fun l => hvImpl l (iMemEmptyElim d l)⟩

end NumberFieldHeightCondition_6

open NumberFieldHeightCondition_6 in
theorem emptyElimEmpty : NumberFieldHeightCondition_6 := fun k _ _ d =>
  ⟨emptyElim_2 d, Empty.elim, rfl, sizeInProof_11 d, heightEqOne_3 k _, emptyElim_7 k d _⟩

end Arithmetic.FixedDegree
