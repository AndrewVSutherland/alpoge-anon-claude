module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.TowerConstants

@[expose] public section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)

namespace ModelIdealCondition_3
open FiltrationWeightTheory

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)

theorem isPointGt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPointInProof 𝓜 c T Θ v) :
    IsPointInProof 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, derivationInProof_2 (fun g => f (c g)) (fun i => f (T i)) P = f (derivationInProof_2 c T P) := fun P => by
    rw [derivationInProof_2, derivationInProof_2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalDerivation (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalDerivation c T Θ a) := fun a => by
    rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem wittVectorGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : AevalCondition_2 I c) : AevalCondition_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem depEqMvPolynomial {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : idealMvPowerSeries K dep) :
    ev K dep (aevalIdentity p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalIdentity p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem depIdentity_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : Pt p ι S)
    (Q : idealMvPowerSeries K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (subfieldIdentity (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def idealInProof_13 : Ideal (idealMvPowerSeries S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ asIdealEqP p 1 J})

abbrev IdealCarrier : Type := idealMvPowerSeries S (fun _ : Fin s => n) ⧸ idealInProof_13 p S s n t

def idealCarrier : Pt p (Fin s) (IdealCarrier p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalIdentity p _ S)

def wittVectorIdealCarrier : WittVector p S →+* WittVector p (IdealCarrier p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem idealCarrierEqIdeal {K : Type} [CommRing K] [Algebra K S] (Q : idealMvPowerSeries K fun _ : Fin s => n) :
    ev K _ (idealCarrier p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← depEqMvPolynomial p]
  exact (subfieldIdentity (Ideal.Quotient.mkₐ K (idealInProof_13 p S s n t)) (aevalIdentity p _ S) Q).symm

theorem idealEqAlgebraMap (x : S) : Ideal.Quotient.mk (idealInProof_13 p S s n t) (C x) = algebraMap S (IdealCarrier p S s n t) x := rfl

theorem coeffIdentity_18 {P P' : idealMvPowerSeries S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealInProof_13 p S s n t) P = Ideal.Quotient.mk _ P') {J : ProjectiveVarietiesCondition fun _ : Fin s => n}
    (hJImpl : asIdealEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealInProof_13, mem_ideal_span_monomial_image] at h
  by_contra hNeInProof
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeInProof)
  have : asIdealEqP p 1 J' ≤ asIdealEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degreeNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ asIdealEqP p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : FrameTopSideSideData Φ B s)

variable (n) in
def towerConstants_3 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) (fun _ : TowerConstantsImpl Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def idealSpan_6 (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n) →ₐ[K] IdealCarrier p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (towerConstants_3 𝓜 n κ v u))

theorem idealSpanEqEval (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) (P : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n) :
    idealSpan_6 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) P := by
  have h : (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (IdealCarrier p S s n t)) (v f)).toRingHom
        (fun x : elimInr (fun _ : Fin s => n) => (idealCarrier p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [idealSpan_6, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, towerConstants_3, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
      exact (subfieldIdentity (IsScalarTower.toAlgHom K S (IdealCarrier p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [idealSpan_6, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, idealCarrier, Pt.map,
        WittVector.map_coeff, DepWittVectorTheory.aevalIdentityEqZero]
  exact DFunLike.congr_fun h P

def wittVectorEval_2 {A : Type} [CommRing A] [Algebra K A] (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : elimInr (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem wittVectorIdealSpan (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom (towerConstants p n ρ f) =
      wittVectorEval_2 ρ (fun g => wittVectorIdealCarrier p S s n t (v g)) (idealCarrier p S s n t) f := by
  rw [towerConstants, map_add, map_one, wittVectorEval_2]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact idealSpanEqEval 𝓜 κ v u _

theorem wittVectorTruncate (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) (i : TowerConstantsImpl Φ s) :
    WittVector.truncate n (WittVector.map (idealSpan_6 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (towerConstants_6 p n i)) = WittVector.truncate n (wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i)) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittVectorIdealCarrier, WittVector.map_coeff, towerConstants_6, Pt.map, WittVector.map_coeff,
    DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : TowerConstantsImpl Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, idealSpan_6, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, towerConstants_3, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, idealEqAlgebraMap]
  rfl
end Main

end ModelIdealCondition_3

open ModelIdealCondition_3 FiltrationWeightTheory in
theorem clearElimPos : ArithmeticTaylorExpansionCondition_2 := by
  intro wittVector_9 clear γ Φ B _ s 𝓜 I elimPos hcomp n t hn
  obtain ⟨N, hN⟩ := wittVector_9 γ Φ B s 𝓜 I elimPos hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J hJImpl => ?_⟩
  obtain ⟨ρ, hρ, hdefImpl⟩ := hN p (ResidueGeometry.PrimeFieldClosure p) n (t + 1) c hn hc
  have hG := towerConstantsMemPow 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < depInProof_2 p a → ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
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
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨carrierInProof, v', hpt', hv'⟩ := hdefImpl (IdealCarrier p S s n t) (fun i => wittVectorIdealCarrier p S s n t (T i))
    (idealCarrier p S s n t) (wittVectorIdealCarrier p S s n t Θ) (fun f => wittVectorIdealCarrier p S s n t (v f)) hptImpl hValuationEqValuationUnit
  have hform := hF (IdealCarrier p S s n t) ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) carrierInProof v'
    (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b)) hpt'.1 hpt'.2.1 hpt'.2.2
  have hv'' : ∀ f, rowInProof n (v' f) (((fun f => wittVectorIdealCarrier p S s n t (v f)) *
      wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) f) := hv'
  have hg0 : (κ.mvPolynomialInProof_4 𝓜 l E v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.mvPolynomialInProof_4 𝓜 l E v u).coeff 0) *
        (κ.mvPolynomialInProof_4 𝓜 l E (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1).coeff 0 := by
    have e : (κ.mvPolynomialInProof_4 𝓜 l E v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 =
        (κ.mvPolynomialInProof_4 𝓜 l E ((fun f => wittVectorIdealCarrier p S s n t (v f)) *
          wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t))
            (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))).coeff 0 := by
      rw [mvPolynomialEqFrame, mvPolynomialEqFrame, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, mvPolynomialIdentity_83, mvPolynomialIdentity_69, WittVector.mul_coeff_zero, wittVectorIdealCarrier, WittVector.map_coeff]
  have htow : ev (ResidueGeometry.PrimeFieldClosure p) _ (κ.towerImpl 𝓜 v' (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))) R =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i) *
        κ.towerImpl 𝓜 (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1 i) R := by
    have h := evalIdentity_5 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : TowerConstantsImpl Φ s => n)
      (fun i => wittVectorIdentity_31 𝓜 κ n (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))
        (fun g => DepWittVectorTheory.wittVectorIffCoeff.2 (hv'' g)) i)
    rw [h, mulLePow_14, show κ.towerImpl 𝓜 (fun f => wittVectorIdealCarrier p S s n t (v f)) (fun b => Units.map (wittVectorIdealCarrier p S s n t) (u b))
      = fun i => wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i) from funext (towerIdentity_3 𝓜 κ _ v u)]
    rfl
  have hIdealSpanIdentity_2 : idealSpan_6 𝓜 t κ v u (towerConstants_4 p 𝓜 κ n l E ρ R) =
      (κ.mvPolynomialInProof_4 𝓜 l E (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => wittVectorIdealCarrier p S s n t (κ.towerImpl 𝓜 v u i) *
        κ.towerImpl 𝓜 (wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom (towerConstants p n ρ f)) =
        wittVectorEval_2 ρ (fun f => wittVectorIdealCarrier p S s n t (v f)) (idealCarrier p S s n t) :=
      funext fun f => wittVectorIdealSpan 𝓜 κ v u ρ f
    have hUnitsGt : (fun b => Units.map (WittVector.map (p := p) (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) fun _ : Fin s => n) →*
          WittVector p (IdealCarrier p S s n t))
        ((1 : Bool → (WittVector p (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : idealSpan_6 𝓜 t κ v u ((κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1).coeff 0) =
        (WittVector.map (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom (κ.mvPolynomialInProof_4 𝓜 l E (towerConstants p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [towerConstants_4, map_mul, map_pow, e1, ← mvPolynomialIdentity_69, hw, hUnitsGt, subfieldIdentity]
    congr 1
    refine DFunLike.congr_fun (evalIdentity_5 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : TowerConstantsImpl Φ s => n) fun i => ?_) R
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [wittVectorTruncate, ← towerIdentity_3 𝓜 κ (WittVector.map (p := p)
      (idealSpan_6 (K := ResidueGeometry.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom) (towerConstants p n ρ) 1 i, hw, hUnitsGt]
  have hL : ev (ResidueGeometry.PrimeFieldClosure p) _ ((fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t) Q =
      Ideal.Quotient.mk _ (ev (ResidueGeometry.PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) Q) := by
    have e : (fun i => wittVectorIdealCarrier p S s n t (T i)) + idealCarrier p S s n t =
        Pt.map (Ideal.Quotient.mkₐ (ResidueGeometry.PrimeFieldClosure p) (idealInProof_13 p S s n t) :
          (idealMvPowerSeries S fun _ : Fin s => n) →+* IdealCarrier p S s n t)
          (Pt.map C T + aevalIdentity p _ S) := by
      rw [Pt.addIdentity_41]
      congr 1
    rw [e, ← subfieldIdentity, Ideal.Quotient.mkₐ_eq_mk]
  have fieldRangeInProof_3 : (ev (ResidueGeometry.PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) Q).coeff J = ev (ResidueGeometry.PrimeFieldClosure p) _ T (D p _ J Q) := by
    classical
    rw [aevalIdentity_10 (Pt.map C T) (aevalIdentity p _ S) Q (s := insert J (isRelPrimeBind p _ (ResidueGeometry.PrimeFieldClosure p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [depEqMvPolynomial, map_monomial, map_one, depIdentity_5, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [depEqMvPolynomial, map_monomial, map_one, depIdentity_5, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have hmkImpl : Ideal.Quotient.mk (idealInProof_13 p S s n t) (ev (ResidueGeometry.PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.mvPolynomialInProof_4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (towerConstants_3 (K := ResidueGeometry.PrimeFieldClosure p) 𝓜 n κ v u :
          (idealMvPowerSeries (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstantsImpl Φ s => n) →+* S) (towerConstants_4 p 𝓜 κ n l E ρ R)) := by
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
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, hClear_2 S v u, mvPolynomialIdentity_49, WittVector.mul_coeff_zero, hpowImpl]
  linear_combination (-((κ.mvPolynomialInProof_4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (ResidueGeometry.PrimeFieldClosure p) _ v)
    (fun x => (κ.towerImpl 𝓜 v u x.1.1).coeff x.1.2) ((towerConstants_4 p 𝓜 κ n l E ρ R).coeff J))) * hab

end Arithmetic.V.WittTaylorExpansion
