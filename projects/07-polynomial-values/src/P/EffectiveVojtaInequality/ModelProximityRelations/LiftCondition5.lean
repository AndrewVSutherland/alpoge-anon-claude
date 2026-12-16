module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.ModelProximityRelations.WittVectorEval

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
  Arithmetic.V.EffectiveForm.ModelProximityRelations.TruncFiltrationTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem mulLeAdd_56 {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have hMulIdentityEqSqrt : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have hitImpl : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => mulLePow_3 hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul hMulIdentityEqSqrt hb
    _ ≤ G' b := hsq.trans (hitImpl.trans (h.2 b))

theorem liftCondition_44 : LiftCondition_93 := by
  intro clear G G' hGG' wittVector_9 γ Φ B _ _ _ s 𝓜 I g elimPos hcomp hbdImpl n t hn
  obtain ⟨N, hMulBound_25, hN⟩ := wittVector_9 γ Φ B s 𝓜 I g elimPos hcomp hbdImpl
  refine ⟨n * N * t, mulLeAdd_56 hGG' hMulBound_25, fun p _ c hc κ l E k Q R hR hF J hJImpl => ?_⟩
  obtain ⟨ρ, hρ, hdefImpl⟩ := hN p (ResidueGeometry.PrimeFieldClosure p) n (t + 1) c hn hc
  have hG := towerConstantsMemPow 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < depInProof_2 p a →
        ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨depIffSupport.2 fun b hb => ((depIffSupport.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left hJImpl (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', hUnivIdentity_3, hClear_2⟩ := wittVectorEqTop (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at hUnivIdentity_3, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, wittVectorIdealCarrier p S s n t (c' g) =
      WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (IdealCarrier p S s n t)) (c g) := fun g => by
    ext j
    simp only [wittVectorIdealCarrier, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (ResidueGeometry.PrimeFieldClosure p) S (IdealCarrier p S s n t) _).symm
  have hptImpl := isPointGt 𝓜 (wittVectorIdealCarrier p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at hptImpl
  have hValuationEqValuationUnit : ∀ J' : ProjectiveVarietiesCondition fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ asIdealEqP p 1 J' →
      ev (ResidueGeometry.PrimeFieldClosure p) _ (idealCarrier p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [idealCarrierEqIdeal, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨carrierInProof, v', hpt', hv'⟩ := hdefImpl (IdealCarrier p S s n t) (fun i => wittVectorIdealCarrier p S s n t (T i))
    (idealCarrier p S s n t) (wittVectorIdealCarrier p S s n t Θ) (fun f => wittVectorIdealCarrier p S s n t (v f)) hptImpl hValuationEqValuationUnit
  have hform := hF (IdealCarrier p S s n t)
    ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) carrierInProof v'
    (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b)) hpt'.1 hpt'.2.1 hpt'.2.2
  have hv'' : ∀ f, rowInProof n (v' f) (((fun f => wittVectorIdealCarrier p S s n t (v f)) *
      wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) f) := hv'
  have hg0 : (κ.mvPolynomialInProof_4 𝓜 l E v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.mvPolynomialInProof_4 𝓜 l E v u).coeff 0) *
        (κ.mvPolynomialInProof_4 𝓜 l E (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f))
          (idealCarrier p S s n t)) 1).coeff 0 := by
    have e : (κ.mvPolynomialInProof_4 𝓜 l E v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 =
        (κ.mvPolynomialInProof_4 𝓜 l E ((fun f => wittVectorIdealCarrier p S s n t (v f)) *
          wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t))
          (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 := by
      rw [mvPolynomialEqFrame, mvPolynomialEqFrame, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, mvPolynomialIdentity_83, mvPolynomialIdentity_69, WittVector.mul_coeff_zero, wittVectorIdealCarrier, WittVector.map_coeff]
  have htow : ev (ResidueGeometry.PrimeFieldClosure p) _
      (κ.towerImpl 𝓜 v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))) R =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i) *
        κ.towerImpl 𝓜 (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f))
          (idealCarrier p S s n t)) 1 i) R := by
    have h := evalIdentity_5 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : TowerConstantsImpl Φ s => n)
      (fun i => wittVectorIdentity_31 𝓜 κ n (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))
        (fun g => DepWittVectorTheory.wittVectorIffCoeff.2 (hv'' g)) i)
    rw [h, mulLePow_14, show κ.towerImpl 𝓜 (fun f => wittVectorIdealCarrier p S s n t (v f))
        (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b)) =
        fun i => wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i) from funext (towerIdentity_3 𝓜 κ _ v u)]
    rfl
  have hIdealSpanIdentity_2 : idealSpan_6 𝓜 t κ v u (towerConstants_4 p 𝓜 κ n l E ρ R) =
      (κ.mvPolynomialInProof_4 𝓜 l E (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f))
          (idealCarrier p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i) *
          κ.towerImpl 𝓜 (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f))
            (idealCarrier p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom (towerConstants p n ρ f)) =
        wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t) :=
      funext fun f => wittVectorIdealSpan 𝓜 κ v u ρ f
    have hUnitsGt : (fun b => Units.map
        (WittVector.map (p := p) (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n)
            fun _ : Fin s => n) →* WittVector p (IdealCarrier p S s n t))
        ((1 : Bool → (WittVector p (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Φ => n)
          fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : idealSpan_6 𝓜 t κ v u ((κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1).coeff 0) =
        (WittVector.map (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [towerConstants_4, map_mul, map_pow, e1, ← mvPolynomialIdentity_69, hw, hUnitsGt, subfieldIdentity]
    congr 1
    refine DFunLike.congr_fun
      (evalIdentity_5 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : TowerConstantsImpl Φ s => n) fun i => ?_) R
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [wittVectorTruncate, ← towerIdentity_3 𝓜 κ
      (WittVector.map (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom)
      (towerConstants p n ρ) 1, hw, hUnitsGt]
  have hL : ev (ResidueGeometry.PrimeFieldClosure p) _ ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) Q =
      Ideal.Quotient.mk _ (ev (ResidueGeometry.PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) Q) := by
    have e : (fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t =
        Pt.map (Ideal.Quotient.mkₐ (ResidueGeometry.PrimeFieldClosure p) (idealInProof_13 p S s n t) :
          (idealMvPowerSeries S fun _ : Fin s => n) →+* IdealCarrier p S s n t) (Pt.map C T + aevalIdentity p _ S) := by
      rw [Pt.addIdentity_41]
      congr 1
    rw [e, ← subfieldIdentity, Ideal.Quotient.mkₐ_eq_mk]
  have fieldRangeInProof_3 : (ev (ResidueGeometry.PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) Q).coeff J =
      ev (ResidueGeometry.PrimeFieldClosure p) _ T (D p _ J Q) := by
    classical
    rw [aevalIdentity_10 (Pt.map C T) (aevalIdentity p _ S) Q (s := insert J (isRelPrimeBind p _ (ResidueGeometry.PrimeFieldClosure p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [depEqMvPolynomial, map_monomial, map_one, depIdentity_5, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [depEqMvPolynomial, map_monomial, map_one, depIdentity_5, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have hmkImpl : Ideal.Quotient.mk (idealInProof_13 p S s n t)
      (ev (ResidueGeometry.PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.mvPolynomialInProof_4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (towerConstants_3 𝓜 n κ v u).toRingHom (towerConstants_4 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, hform, hg0, htow, map_mul, idealEqAlgebraMap, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← hIdealSpanIdentity_2]
    rfl
  have hcoeff : ev (ResidueGeometry.PrimeFieldClosure p) _ T (D p _ J Q) = (κ.mvPolynomialInProof_4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (ResidueGeometry.PrimeFieldClosure p) _ v) (fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2)
        ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeffIdentity_18 hmkImpl hJImpl
    rw [fieldRangeInProof_3, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (elimPos (WittVector p S) c' T Θ v (wittVectorGt _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have hpowImpl : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, hClear_2 S v u, mvPolynomialIdentity_49, WittVector.mul_coeff_zero, hpowImpl]
  linear_combination (-((κ.mvPolynomialInProof_4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (ResidueGeometry.PrimeFieldClosure p) _ v) (fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2)
      ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J))) * hab

end Arithmetic.V.EffectiveForm.ModelProximityRelations
