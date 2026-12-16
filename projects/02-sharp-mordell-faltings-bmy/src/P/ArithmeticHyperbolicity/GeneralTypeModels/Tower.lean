import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace primeComplInProof

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem evalIff {N : ℕ} {S : Type} [CommRing S] [Algebra L S] {G : MvPolynomial (Fin N) L} {e : ℕ}
    (hG : G.IsHomogeneous e) (c : S) (v : Fin N → S) :
    aeval (fun i => c * v i) G = c ^ e * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hG (mem_support_iff.mp hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem aevalMemIdeal_11 {N : ℕ} (g : Fin N → L) (P : MvPolynomial (Fin N) L) :
    P - C (aeval g P) ∈
      Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L)) := by
  set I := Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L))
  rw [← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ L I =
      (Ideal.Quotient.mkₐ L I).comp ((Algebra.ofId L _).comp (aeval g)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.algebraMap_eq]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have := DFunLike.congr_fun h P
  simpa [MvPolynomial.algebraMap_eq] using this

def mvPolynomialChart (V : Model L K) (b : Fin (V.M + 1)) : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] V.chartImpl b :=
  aeval fun a => ⟨V.x a / V.x b, chartMembership_2 V b a⟩

theorem aevalIdentity_805 (V : Model L K) (b : Fin (V.M + 1)) (P : MvPolynomial (Fin (V.M + 1)) L) :
    (mvPolynomialChart V b P : K) = aeval (fun a => V.x a / V.x b) P := by
  rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, mvPolynomialChart, comp_aeval]
  rfl

theorem cIdentity_80 (V : Model L K) (b : Fin (V.M + 1)) (c : V.chartImpl b) : ∃ P, mvPolynomialChart V b P = c := by
  have h := c.2
  change (c : K) ∈ Algebra.adjoin L (Set.range fun i => V.x i / V.x b) at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Subtype.ext (by rw [aevalIdentity_805]; exact hP)⟩

section ev

variable {V : Model L K} {b : Fin (V.M + 1)} {y : Fin (V.M + 1) → L}
  (hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
    aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0)

variable (y) in
def germInProof_7 (c : V.chartImpl b) : L := aeval (fun a => y a / y b) (cIdentity_80 V b c).choose

include hcp in
theorem aevalIdentity_602 (P : MvPolynomial (Fin (V.M + 1)) L) :
    germInProof_7 y (mvPolynomialChart V b P) = aeval (fun a => y a / y b) P := by
  have hQ := (cIdentity_80 V b (mvPolynomialChart V b P)).choose_spec
  have h := hcp ((cIdentity_80 V b (mvPolynomialChart V b P)).choose - P) (by
    rw [map_sub, ← aevalIdentity_805, ← aevalIdentity_805, hQ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

def bindEqEval : V.chartImpl b →ₐ[L] L where
  toFun := germInProof_7 y
  map_one' := by rw [← map_one (mvPolynomialChart V b), aevalIdentity_602 hcp, map_one]
  map_mul' c d := by
    obtain ⟨P, rfl⟩ := cIdentity_80 V b c
    obtain ⟨Q, rfl⟩ := cIdentity_80 V b d
    rw [← map_mul, aevalIdentity_602 hcp, aevalIdentity_602 hcp, aevalIdentity_602 hcp, map_mul]
  map_zero' := by rw [← map_zero (mvPolynomialChart V b), aevalIdentity_602 hcp, map_zero]
  map_add' c d := by
    obtain ⟨P, rfl⟩ := cIdentity_80 V b c
    obtain ⟨Q, rfl⟩ := cIdentity_80 V b d
    rw [← map_add, aevalIdentity_602 hcp, aevalIdentity_602 hcp, aevalIdentity_602 hcp, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (mvPolynomialChart V b) r, aevalIdentity_602 hcp, AlgHom.commutes]

theorem aevalIdentity_583 (P : MvPolynomial (Fin (V.M + 1)) L) :
    bindEqEval hcp (mvPolynomialChart V b P) = aeval (fun a => y a / y b) P :=
  aevalIdentity_602 hcp P

def atTopElim : PrimeSpectrum (V.chartImpl b) := ⟨RingHom.ker (bindEqEval hcp), RingHom.ker_isPrime _⟩

theorem asIdealIff_9 (c : V.chartImpl b) : c ∈ (atTopElim hcp).asIdeal ↔ bindEqEval hcp c = 0 := RingHom.mem_ker

end ev

section loc

variable {V : Model L K} {b : Fin (V.M + 1)} (q : PrimeSpectrum (V.chartImpl b))

theorem boxIdentity_2 : V.chartImpl b ≤ detLog q := fun _ h => aMemLocalRing q h

def chartDetLog : Algebra (V.chartImpl b) (detLog q) := (Subalgebra.inclusion (boxIdentity_2 q)).toRingHom.toAlgebra

attribute [local instance] chartDetLog

theorem towerImpl : IsScalarTower L (V.chartImpl b) (detLog q) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem instIsLocalizationAtPrime : IsLocalization q.asIdeal.primeCompl (detLog q) := by
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun r => ?_, fun {a c} h => ?_⟩
  · exact isUnit_iff_exists_inv.2 ⟨⟨((s : V.chartImpl b) : K)⁻¹, localRingMembership s.2⟩,
      Subtype.ext (mul_inv_cancel₀ (dNeZero s.2))⟩
  · obtain ⟨s, hs, h⟩ := detLogIffSubring.1 r.2
    exact ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext (by
      change (r : K) * (s : K) = (s : K) * r
      ring)⟩
  · have h0 := congrArg (fun r : detLog q => (r : K)) h
    have h' : a = c := Subtype.ext h0
    exact ⟨1, by rw [h']⟩

end loc

attribute [local instance] chartDetLog

theorem rangeEqIdeal (hAnalyticAtLeMax : EtaleCoordinates_2) (hFPImpl : CharZeroIsNoetherianRingCondition) (scaleInProof_5 : ChartAlgebraMapCondition) : CharZeroModelCondition_19 := by
  intro L K _ _ _ _ V n y hn hy hs
  obtain ⟨b, σ, hyb, hrel⟩ := hs
  have hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
      aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0 :=
    fun P => scaleInProof_5 L K V y b P hy hyb
  set f : Fin (V.M + 1) → K := fun a => V.x a / V.x b with hf
  set g : Fin (V.M + 1) → L := fun a => y a / y b with hg
  set q := atTopElim hcp with hq
  have := instIsLocalizationAtPrime q
  have := towerImpl q
  have hU : ∀ s : q.asIdeal.primeCompl, IsUnit (bindEqEval hcp (s : V.chartImpl b)) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((asIdealIff_9 hcp _).2 h)
  let addSubmonoidGt_3 : detLog q →ₐ[L] L := IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) hU
  have hRingHomIdentity_8 : ∀ c, addSubmonoidGt_3 (algebraMap (V.chartImpl b) (detLog q) c) = bindEqEval hcp c := fun c =>
    IsLocalization.lift_eq hU c
  have hmul : ∀ (r : detLog q) (s c : V.chartImpl b), (s : K) * r = c → addSubmonoidGt_3 r * bindEqEval hcp s = bindEqEval hcp c := by
    intro r s c h
    have h' : r * algebraMap _ (detLog q) s = algebraMap _ _ c :=
      Subtype.ext (by change (r : K) * s = c; rw [mul_comm, h])
    rw [← hRingHomIdentity_8, ← hRingHomIdentity_8, ← map_mul, h']
  let mvPolynomialDetLog : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] detLog q :=
    (IsScalarTower.toAlgHom L (V.chartImpl b) (detLog q)).comp (mvPolynomialChart V b)
  have hAevalIdentity_122 : ∀ P, (mvPolynomialDetLog P : K) = aeval f P := fun P => aevalIdentity_805 V b P
  have hAevalIdentity_228 : ∀ P, addSubmonoidGt_3 (mvPolynomialDetLog P) = aeval g P := fun P => (hRingHomIdentity_8 _).trans (aevalIdentity_583 hcp P)
  have hunit : ∀ r : detLog q, addSubmonoidGt_3 r ≠ 0 → IsUnit r := by
    intro r h
    obtain ⟨s, hs, hsr⟩ := detLogIffSubring.1 r.2
    have hs' : bindEqEval hcp s ≠ 0 := fun h' => hs ((asIdealIff_9 hcp _).2 h')
    have hc : bindEqEval hcp ⟨_, hsr⟩ ≠ 0 := by rw [← hmul r s ⟨_, hsr⟩ rfl]; exact mul_ne_zero h hs'
    have hcqImpl : (⟨_, hsr⟩ : V.chartImpl b) ∉ q.asIdeal := fun h' => hc ((asIdealIff_9 hcp _).1 h')
    have hr0 : (r : K) ≠ 0 := fun h' => dNeZero hcqImpl (by simp [h'])
    refine isUnit_iff_exists_inv.2 ⟨⟨(r : K)⁻¹, detLogIffSubring.2 ⟨⟨_, hsr⟩, hcqImpl, ?_⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hr0)⟩
    change (s : K) * r * (r : K)⁻¹ ∈ V.chartImpl b
    rw [mul_inv_cancel_right₀ hr0]
    exact s.2
  let t : Fin n → detLog q := fun j => mvPolynomialDetLog (X (σ j) - C (g (σ j)))
  let z : Fin n → K := fun j => (t j : K)
  have hspanI : ∀ r : detLog q, addSubmonoidGt_3 r = 0 ↔ r ∈ Ideal.span (Set.range t) := by
    intro r
    constructor
    · intro h0
      obtain ⟨s, hs, hsr⟩ := detLogIffSubring.1 r.2
      obtain ⟨P, hP⟩ := cIdentity_80 V b ⟨_, hsr⟩
      have hPz : aeval g P = 0 := by
        have h1 := hmul r s ⟨_, hsr⟩ rfl
        rw [h0, zero_mul, ← hP, aevalIdentity_583] at h1
        exact h1.symm
      have hmemP := aevalMemIdeal_11 g P
      rw [hPz, map_zero, sub_zero] at hmemP
      have h1 : mvPolynomialDetLog P ∈ Ideal.span (Set.range t) := by
        have h2 := Ideal.mem_map_of_mem mvPolynomialDetLog hmemP
        rw [Ideal.map_span] at h2
        refine (Ideal.span_le.2 ?_) h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨placeValuationIdentity, toLocInProof_2, hsP, hEvalIdentity_2⟩ := hrel i
        have hQ : mvPolynomialDetLog (placeValuationIdentity * (X i - C (y i / y b)) - ∑ j, toLocInProof_2 j * (X (σ j) - C (y (σ j) / y b)))
            = 0 := Subtype.ext (by rw [hAevalIdentity_122]; exact hEvalIdentity_2)
        rw [map_sub, map_mul, map_sum, sub_eq_zero] at hQ
        simp only [map_mul] at hQ
        obtain ⟨w, hw⟩ := (hunit (mvPolynomialDetLog placeValuationIdentity) (by rw [hAevalIdentity_228]; exact hsP)).exists_left_inv
        have h3 : mvPolynomialDetLog (X i - C (g i)) = w * ∑ j, mvPolynomialDetLog (toLocInProof_2 j) * t j := by
          rw [← hQ, ← mul_assoc, hw, one_mul]
        rw [SetLike.mem_coe, h3]
        exact Ideal.mul_mem_left _ _
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
      have h2 : r * algebraMap _ (detLog q) s = mvPolynomialDetLog P := Subtype.ext (by
        rw [hAevalIdentity_122, ← aevalIdentity_805, hP]
        change (r : K) * s = s * r
        ring)
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (detLog q)
        (⟨s, hs⟩ : q.asIdeal.primeCompl)).exists_right_inv
      have h3 : r = mvPolynomialDetLog P * w := by rw [← h2, mul_assoc, hw, mul_one]
      rw [h3]
      exact Ideal.mul_mem_right _ _ h1
    · intro h
      have hle : Ideal.span (Set.range t) ≤ RingHom.ker addSubmonoidGt_3 := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [t, hAevalIdentity_228]
      exact hle h
  have hzeroImpl : ∀ r : detLog q, (r : K) ∈ idealMvPolynomial_11 V b q ↔ addSubmonoidGt_3 r = 0 := by
    intro r
    constructor
    · rintro ⟨s, a, hs, ha, h⟩
      have h1 := hmul r s a h
      rw [(asIdealIff_9 hcp a).1 ha] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h' => hs ((asIdealIff_9 hcp _).2 h')
    · intro h0
      obtain ⟨s, hs, hsr⟩ := detLogIffSubring.1 r.2
      refine ⟨s, ⟨_, hsr⟩, hs, (asIdealIff_9 hcp _).2 ?_, rfl⟩
      rw [← hmul r s ⟨_, hsr⟩ rfl, h0, zero_mul]
  have hspanImpl : isUnitGtElim (V.localRingImpl b q) z = idealMvPolynomial_11 V b q := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      let cr : Fin n → detLog q := fun i => ⟨c i, detLogIffSubring.2 (hc i)⟩
      have h1 : (∑ i, c i * z i) = ((∑ i, cr i * t i : detLog q) : K) := by
        simp [cr, z]
      rw [h1, hzeroImpl]
      exact (hspanI _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨cr, rfl⟩)
    · intro hw
      have hLogLeR : w ∈ detLog q := localRingInclusion_2 q hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
        ((hspanI ⟨w, hLogLeR⟩).1 ((hzeroImpl ⟨w, hLogLeR⟩).1 hw))
      refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
      have h1 := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h1
      exact h1.symm
  have hmax : q.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (bindEqEval hcp) fun a => ⟨algebraMap L _ a, by simp⟩
  obtain ⟨D, hSpanGtWithLp, hpres⟩ := hAnalyticAtLeMax L K V n b q z hn hmax hspanImpl
  let KillKillData : Fin n → Derivation L (detLog q) (detLog q) := fun i => Derivation.mk'
    { toFun := fun r => ⟨D i r, detLogIffSubring.2 (hpres q le_rfl i r (detLogIffSubring.1 r.2))⟩
      map_add' := fun r s => Subtype.ext (by simp)
      map_smul' := fun c r => Subtype.ext (by simp) }
    (fun r s => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))
  have hDr : ∀ a i, KillKillData a (t i) = if a = i then 1 else 0 := by
    intro a i
    apply Subtype.ext
    change D a (z i) = ((if a = i then (1 : detLog q) else 0 : detLog q) : K)
    rw [hSpanGtWithLp.1 a i]
    split_ifs <;> rfl
  have hnoeth : IsNoetherianRing (V.chartImpl b) := by
    classical
    exact isNoetherianRing_of_fg (R := L) ⟨Finset.univ.image f, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  have : IsNoetherianRing (detLog q) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl (detLog q) hnoeth
  obtain ⟨-, hK⟩ := hFPImpl n L (detLog q) addSubmonoidGt_3 t KillKillData hunit hspanI hDr
  have : IsFractionRing (detLog q) K := IsFractionRing.of_field (R := detLog q) (K := K) fun w => by
    obtain ⟨a, s, ha, hs, -, rfl⟩ := evalDistinct_3 V b w
    exact ⟨⟨a, boxIdentity_2 q ha⟩, ⟨s, boxIdentity_2 q hs⟩, rfl⟩
  obtain ⟨A, φ, hvalImpl, logHeightLeFinrank⟩ := hK K
  refine ⟨A, φ, hvalImpl, fun G H e hG hH polynomialEval_20 => ?_⟩
  have hxb : V.x b ≠ 0 := V.x_ne b
  have hX : V.x = fun a => V.x b * f a := funext fun a => (mul_div_cancel₀ _ hxb).symm
  have hY : y = fun a => y b * g a := funext fun a => (mul_div_cancel₀ _ hyb).symm
  have hEvalNeZero : aeval V.x G = V.x b ^ e * aeval f G := by
    conv_lhs => rw [hX]
    exact evalIff hG _ _
  have hAevalIdentity_5 : aeval V.x H = V.x b ^ e * aeval f H := by
    conv_lhs => rw [hX]
    exact evalIff hH _ _
  have polynomialEval_19 : aeval y G = y b ^ e * aeval g G := by
    conv_lhs => rw [hY]
    exact evalIff hG _ _
  have hAevalIdentity_97 : aeval y H = y b ^ e * aeval g H := by
    conv_lhs => rw [hY]
    exact evalIff hH _ _
  have carrierInProof_20 : aeval g H ≠ 0 := by
    rw [hAevalIdentity_97] at polynomialEval_20
    exact right_ne_zero_of_mul polynomialEval_20
  obtain ⟨v, hvImpl⟩ := (hunit (mvPolynomialDetLog H) (by rw [hAevalIdentity_228]; exact carrierInProof_20)).exists_right_inv
  have hv' : aeval f H * (v : K) = 1 := by
    rw [← hAevalIdentity_122]
    exact congrArg Subtype.val hvImpl
  have hfH : aeval f H ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have hValueEqZero_23 : (v : K) = (aeval f H)⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hr : ((mvPolynomialDetLog G * v : detLog q) : K) = aeval V.x G / aeval V.x H := by
    rw [Subalgebra.coe_mul, hAevalIdentity_122, hValueEqZero_23, hEvalNeZero, hAevalIdentity_5]
    field_simp [pow_ne_zero e hxb]
  have hMulEqMapMul_3 : addSubmonoidGt_3 (mvPolynomialDetLog H) * addSubmonoidGt_3 v = 1 := by rw [← map_mul, hvImpl, map_one]
  rw [hAevalIdentity_228] at hMulEqMapMul_3
  have hResIdentity_10 : addSubmonoidGt_3 (mvPolynomialDetLog G * v) = aeval y G / aeval y H := by
    rw [map_mul, hAevalIdentity_228, eq_inv_of_mul_eq_one_right hMulEqMapMul_3, polynomialEval_19, hAevalIdentity_97]
    field_simp [pow_ne_zero e hyb]
  obtain ⟨h, hφ⟩ := logHeightLeFinrank (mvPolynomialDetLog G * v)
  rw [← hr]
  exact ⟨h, hφ.trans hResIdentity_10⟩

end primeComplInProof

theorem primeComplInProof : EtaleCoordinatesCondition_16 := fun hAnalyticAtLeMax hFPImpl scaleInProof_5 =>
  primeComplInProof.rangeEqIdeal hAnalyticAtLeMax hFPImpl scaleInProof_5

end Arithmetic.GeneralTypeModels
