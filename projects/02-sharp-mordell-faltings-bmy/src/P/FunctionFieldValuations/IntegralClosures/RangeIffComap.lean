import P.FunctionFieldValuations.IntegralClosures.YMembership
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace Arithmetic.FunctionFieldValuations.PowerBasisBivariateTheory
open AlgebraicFunctionFields.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]

omit [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] in
theorem valuationSubringEqTop : (⊤ : ValuationSubring K).toSubring = ⊤ := by
  ext x
  simp

theorem isIntegralEqAeval (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {y : L} (hy : y ∈ subringInProof_23 W.toSubring f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen W.toSubring {f} := by
  have hc := h.closure K L W hW f hf
  obtain ⟨p, hp, hpW⟩ := hc.2.2.2.2.2.1 y hy
  have hp' : ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) = aeval f p := hp
  rw [hp']
  exact aevalGtElim (Set.mem_singleton f) hpW

theorem traceMemGen (h : ContractDataContractData) {f : L} (hf : Transcendental K f) {y : L}
    (hy : y ∈ subringInProof_23 (⊤ : Subring K) f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen (⊤ : Subring K) {f} := by
  rw [← valuationSubringEqTop] at hy ⊢
  exact isIntegralEqAeval h ⊤ (fun _ => trivial) hf hy

theorem coeffIdentity_369 (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (c : K⟮f⟯) (hc : (c : L) ∈ subringInProof_23 W.toSubring f) :
    ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ aeval f p = (c : L) := by
  have := finiteDimensionalInProof_9 hf
  obtain ⟨p, hp, hpW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hc
  have hp' : ((Algebra.trace K⟮f⟯ L (algebraMap K⟮f⟯ L c) : K⟮f⟯) : L) = aeval f p := hp
  rw [Algebra.trace_algebraMap] at hp'
  have hn : (finrank K⟮f⟯ L : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hi : (finrank K⟮f⟯ L : K)⁻¹ ∈ W := by simpa using hW ((finrank K⟮f⟯ L : ℚ)⁻¹)
  refine ⟨Polynomial.C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
  · rw [coeff_C_mul]
    exact W.mul_mem _ _ hi (hpW j)
  · have e : ((finrank K⟮f⟯ L • c : K⟮f⟯) : L) = algebraMap K L (finrank K⟮f⟯ L : K) * (c : L) := by
      rw [map_natCast, ← nsmul_eq_mul]
      exact map_nsmul (algebraMap K⟮f⟯ L) _ c
    rw [map_mul, aeval_C, ← hp', e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

omit [IsAlgClosed K] [CharZero K] in
theorem minpolyMembership_2 (R : Subring K) {f : L} (hf : Transcendental K f) {z : L} (hz : z ∈ subringInProof_23 R f) (i : ℕ) :
    (((minpoly K⟮f⟯ z).coeff i : K⟮f⟯) : L) ∈ subringInProof_23 R f := by
  have := finiteDimensionalInProof_9 hf
  obtain ⟨p, hp, hpz⟩ := subringIffIsIntegral.1 hz
  have hle : gen R {f} ≤ K⟮f⟯.toSubring :=
    genBound.2 ⟨fun a _ => K⟮f⟯.algebraMap_mem a, fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self K f⟩
  let ι : gen R {f} →+* K⟮f⟯ := (gen R {f}).subtype.codRestrict K⟮f⟯ fun x => hle x.2
  have hι : (algebraMap K⟮f⟯ L).comp ι = algebraMap (gen R {f}) L := RingHom.ext fun _ => rfl
  have h1 : minpoly K⟮f⟯ z ∣ p.map ι := minpoly.dvd _ _ (by rw [aeval_def, eval₂_map, hι]; exact hpz)
  have h2 := Polynomial.map_dvd (algebraMap K⟮f⟯ L) h1
  rw [Polynomial.map_map, hι] at h2
  have h3 := isIntegral_coeff_of_dvd p _ hp
    ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map (algebraMap K⟮f⟯ L)) h2 i
  rw [coeff_map] at h3
  exact subringIffIsIntegral.2 h3

theorem monicEqMinpoly (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ subringInProof_23 W.toSubring f) :
    ∃ G : K[X][Y], G.Monic ∧ (∀ i j, (G.coeff i).coeff j ∈ W) ∧
      G.map (aeval f).toRingHom = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  have := finiteDimensionalInProof_9 hf
  have key := fun i => coeffIdentity_369 h W hW hf _ (minpolyMembership_2 W.toSubring hf hz i)
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮f⟯) z)).map (algebraMap K⟮f⟯ L)
  have hl : (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) ∈ lifts (aeval f : K[X] →ₐ[K] L).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨p, -, hp⟩ := key i
    exact ⟨p, by rw [coeff_map]; exact hp⟩
  obtain ⟨G, hG, -, monicInProof_33⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨G, monicInProof_33, fun i j => ?_, hG⟩
  obtain ⟨p, hpW, hp⟩ := key i
  have e : aeval f (G.coeff i) = aeval f p := by
    have := congrArg (fun g => Polynomial.coeff g i) hG
    simp only [coeff_map] at this
    rw [hp]
    exact this
  rw [transcendental_iff_injective.1 hf e]
  exact hpW j

theorem rangeIffComap (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q) (hν : ν.ContinuousOnClosedBallCondition) (j : Fin m) :
    (Q j).1 f ≤ 1 ∧ (Q j).ev f ∈ W := by
  have hB := h.basic K L W hW
  obtain ⟨a, ha, ho⟩ := hν.1 (ν.logLeLogHeight j) (.inr ⟨j, rfl⟩)
  have haW : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
  obtain ⟨hab, hb⟩ := hB.2.2.2.1 (ν.logLeLogHeight j)
  obtain ⟨fixInProof_2, hQ⟩ := hB.2.2.2.2 (Q j)
  have hfVImpl : f ∈ (ν.logLeLogHeight j).1.V := (ν.hMem_4 j).1
  have h1 : f - algebraMap K L a ∈ (ν.logLeLogHeight j).ring :=
    (hb _).2.1.2 ⟨sub_mem hfVImpl (((ν.logLeLogHeight j).1.above a).2 haW), (valuationSubringInProof.vAddIffValuation _ _).1 (by rw [ho]; norm_num)⟩
  have h2 : f ∈ (ν.logLeLogHeight j).ring := by simpa using add_mem h1 ((hab a).2 haW)
  have hfc : f ∈ subringInProof_23 W.toSubring f :=
    subringIffIsIntegral.2 (isIntegral_algebraMap (x := (⟨f, genMembership (Set.mem_singleton f)⟩ : gen W.toSubring {f})))
  have h3 : f ∈ (ν.logLeLogHeight j).detLog f :=
    Subring.subset_closure ⟨f, by simp, h2, 1, one_mem _, map_one _, by rwa [one_mul]⟩
  rw [ν.centre j] at h3
  exact (hQ f).2.1.1 ((h.contractInProof K L W hW f ν.tr _ fixInProof_2).2.2.1 h3)

end Arithmetic.FunctionFieldValuations.PowerBasisBivariateTheory
