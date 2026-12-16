import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToEPad

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices MvPolynomial
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]

theorem mulEqSubring (h : IsRegularIsAdicCompleteCondition p O) (k : (idealValuationSubring p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ i u, IsUnit u ∧ a = p ^ i * u := by
  classical
  have e : ∃ i, ¬ (p : O) ^ (i + 1) ∣ a := not_forall.1 fun u => n (isHausdorff h fun i => (pow_dvd_pow _ i.le_succ).trans (u i))
  obtain ⟨u, r⟩ : (p : O) ^ Nat.find e ∣ a := by
    cases z : Nat.find e with
    | zero => simp
    | succ i => exact not_not.1 (Nat.find_min e (z ▸ i.lt_succ_self))
  exact ⟨_, u, isUnitInProof_3 h k fun ⟨c, q⟩ => Nat.find_spec e ⟨c, r.trans (by rw [q]; ring)⟩, r⟩
theorem mvPolynomialEqAdjoin (h : IsRegularIsAdicCompleteCondition p O) (k : (idealValuationSubring p O).IsMaximal) : IsDomain O :=
  have : Nontrivial O := ⟨0, 1, fun u => k.ne_top ((Ideal.eq_top_iff_one _).2 (u ▸ zero_mem _))⟩
  have : NoZeroDivisors O := ⟨fun {a b} u => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, c, v, rfl⟩ := mulEqSubring h k n
    exact ((h.1.pow i).mul v.isRegular).1 (u.trans (mul_zero _).symm)⟩
  NoZeroDivisors.to_isDomain O
theorem isUnitInProof_18 (h : IsAdicComplete (idealValuationSubring p A) A) {n : ℕ} (c : n.Coprime p) : IsUnit (n : A) := by
  obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom A)
  exact isUnit_of_mul_isUnit_right (isUnitInProof_2 h isUnit_one (b := r * n) ⟨-s, by simp only [eq_intCast, Int.cast_natCast] at t; linear_combination t⟩)
abbrev mvPolynomialInProof_7 (t : Fin m → R) : MvPolynomial (Fin m) ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem mvPolynomialIdentity_129 {t : Fin m → R} {t' : Fin m → B} {x : R →+* A} {y : B →+* A} (h : ∀ i, x (t i) = y (t' i)) : x.comp (mvPolynomialInProof_7 t) = y.comp (mvPolynomialInProof_7 t') :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simpa using h i
theorem submoduleMembership_2 (toAffinePoint : PrimeMatrixCondition) (w : valuationSubringInProof_5 p W) (h : IsRegularIsAdicCompleteCondition p R) {t : Fin m → R} (etaleLam : EtaleIdealCondition p (mvPolynomialInProof_7 t)) : ∃ (U : PadEtaleLamMvPolynomialMvPowerData p W m) (x : R →+* U.S),
    (∀ i, x (t i) = U.t i) ∧ ∀ (A : Type) [CommRing A] (j : W →+* A) (ξ : R →+* A), IsAdicComplete (idealValuationSubring p A) A →
      ∃ y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j := by
  have := mvPolynomialEqAdjoin w.2.1 w.2.2.1
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := toAffinePoint p _ R (MvPolynomial (Fin m) W) _ w.1 h etaleLam (mvPolynomialInProof_7 X) (IsRegular.of_ne_zero (by
    rw [← map_natCast C, Ne, C_eq_zero]; exact w.2.1.1.ne_zero))
  refine ⟨⟨B, i.comp C, fun l => i (X l), h1, (show i = eval₂Hom (i.comp C) fun l => i (X l) from
    ringHom_ext (by simp) (by simp)) ▸ h2⟩, y,
    fun l => by simpa using DFunLike.congr_fun h3 (X l), fun A _ j ξ c => ?_⟩
  obtain ⟨z, ⟨a, b⟩, -⟩ := h4 A (eval₂Hom j (ξ ∘ t)) ξ c (mvPolynomialIdentity_129 (by simp))
  exact ⟨z, b, RingHom.ext fun r => (DFunLike.congr_fun a _).trans (eval₂Hom_C _ _ r)⟩
theorem powDvdEval (el : IdealIsAdicCompleteCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (w : valuationSubringInProof_5 p W) (h : IsRegularIsAdicCompleteCondition p R) {t : Fin m → R} (etaleLam : EtaleIdealCondition p (mvPolynomialInProof_7 t)) {U : PadEtaleLamMvPolynomialMvPowerData p W m} {x : R →+* U.S}
    (matrixInProof_30 : ∀ i, x (t i) = U.t i) (o : IsRegularIsAdicCompleteCondition p O) (k : (idealValuationSubring p O).IsMaximal) (y : U.S →+* O) (v : κ' → O) (𝒪 : Set ((R →+* W) × (κ' → W))) (i : ℕ)
    (H : ∀ f : MvPolynomial (R ⊕ κ') W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ f.eval₂ (.id W) (Sum.elim o.1 o.2)) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ' U.S)
    (hF : ∀ o ∈ 𝒪, ∀ z ∈ U.mvPowerSeries_2, z.comp x = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := id etaleLam
  obtain ⟨n, a, b, e1, e2⟩ := epImpl _ _ f f1
  choose s hs using mk_surjective (I := idealValuationSubring p R)
  have ev : ∀ (T : Type) [CommRing T] (z : U.S →+* T) (ξ : R → T) (u : κ' → T),
      ((∑ l, C (x (s (a l))) * X (.inl (s (b l)))) ^ i * rename Sum.inr F).eval₂ z (Sum.elim ξ u) =
        (∑ l, z (x (s (a l))) * ξ (s (b l))) ^ i * F.eval₂ z u := fun T _ z ξ u => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ') O y (Sum.elim (y.comp x) v) ((fun o => (o.1 ∘ t, Sum.elim o.1 o.2)) '' 𝒪) i k (fun g u => by
    have := H (rename (Sum.elim (Sum.inl ∘ t) id) g) fun o q => (u _ ⟨o, q, rfl⟩).trans (dvd_of_eq (by
      rw [eval₂_rename]; exact congrArg (g.eval₂ _) (funext (by rintro (_ | _) <;> rfl))))
    rw [eval₂_rename] at this
    exact this.trans (dvd_of_eq (congrArg (g.eval₂ _) (funext (by rintro (l | _); exacts [congrArg y (matrixInProof_30 l), rfl]))))) _ (by
    rintro _ ⟨⟨ξ, u⟩, q, rfl⟩ z r c
    refine Dvd.dvd.trans ?_ (ev W z ξ u).symm.dvd
    by_cases d : (p : W) ∣ ∑ l, z (x (s (a l))) * ξ (s (b l))
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    have c' : (z.comp x).comp (mvPolynomialInProof_7 t) = ξ.comp (mvPolynomialInProof_7 t) := mvPolynomialIdentity_129 fun l => (congrArg z (matrixInProof_30 l)).trans (congrFun c l)
    have g : ∀ (ξ : R →+* W) r, Ideal.quotientMap _ ξ (PureShimura.FrobeniusLifts.atomBound ξ) r = mk (idealValuationSubring p W) (ξ (s r)) := fun ξ r => by
      rw [← Ideal.quotientMap_mk (H := PureShimura.FrobeniusLifts.atomBound ξ), hs]
    refine (hF _ q z r ((el p _ R W _ w.1 h etaleLam _ w.2.1.2 (Ideal.mem_span_singleton_self _) _ ((mk _).comp ξ) rfl).unique
      ⟨RingHom.ext fun r => ?_, c'⟩ ⟨rfl, rfl⟩)).mul_left _
    have := e2 _ (Ideal.quotientMap _ _ (PureShimura.FrobeniusLifts.atomBound (z.comp x))) (Ideal.quotientMap _ ξ (PureShimura.FrobeniusLifts.atomBound ξ))
      (Ideal.Quotient.ringHom_ext (by
        rw [RingHom.comp_assoc, RingHom.comp_assoc _ f, f2]
        exact congrArg (mk _).comp c')) (mk _ r)
    simp only [g _ (a _), g _ (b _), ← map_mul, ← map_sum] at this
    exact sub_eq_zero.1 (((isUnitInProof_3 w.2.1 w.2.2.1 d).map (mk _)).mul_right_eq_zero.1 this))
  rw [ev] at this
  refine (IsUnit.pow i (isUnitInProof_2 o.2 isUnit_one ?_)).dvd_mul_left.1 this
  simpa using mapDvdIsSaturatedDvd (y.comp x) (a := ∑ l, s (a l) * s (b l) - 1) (mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [hs] using e1)))

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N M : ℕ} {κ : FlipCondition D.n (expAevalIdentity p)}
theorem valuationMembership (a : MvPolynomialTotalDegreeCondition e L) : EtaleIdealCondition p (mvPolynomialInProof_7 a.t) := by
  obtain ⟨f, f1, f2⟩ := a.etaleLam
  have k : RingHom.ker (map (σ := Fin e.s.m) (Int.castRingHom (ZMod p))) = idealValuationSubring p _ := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨f.comp (Ideal.Quotient.lift _ _ fun _ h => k.ge h), RingHom.Etale.stableUnderComposition _ f (.of_bijective
    ⟨RingHom.lift_injective_of_ker_le_ideal _ _ k.le, Ideal.Quotient.lift_surjective_of_surjective _ _
      (map_surjective _ (ZMod.ringHom_surjective _))⟩) f1, ringHom_ext' (RingHom.ext_int _ _) fun i =>
        (congrArg f (map_X _ i)).trans ((f2 i).trans (congrArg _ (eval₂Hom_X' _ _ i).symm))⟩
theorem powDivisibility_17 {E₀} {a a' : MvPolynomialTotalDegreeCondition e (3 * M)} (r : SubmoduleMatrixCondition e E₀) (c : M.Coprime p) (h : a ∈ e.𝒜 _) (h' : a' ∈ e.𝒜 _) {j : e.W →+* A} {x x' Γ}
    (P : matrixPowerSeries e N a a' κ j x x' Γ) (i : ℕ) (f) (k : ∀ α y ξ finiteIndexInProof Γ', SingleLieSubalgebraCases e N α y → ConstVarSaturationData e N a a' κ α y (e.ι.comp ξ) (e.ι.comp finiteIndexInProof) (Γ'.map e.ι) →
      (p : e.W) ^ i ∣ val e a a' (.id _) ξ finiteIndexInProof Γ' f) : (p : A) ^ i ∣ val e a a' j x x' Γ f := P i f fun α y _ _ _ o t => by
  obtain ⟨-, ξ, finiteIndexInProof, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := submonoidClosure r c h h' o t
  exact (powerSeriesIff e.ι (k α y _ _ _ o t)).trans (unfoldSearchProcedureGt _ _ _ _ _ f).dvd
theorem etaleLamMatrix (w : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (rtImpl : LogHeightCondition) (etaleLam : SubmoduleSystemOverCondition) (up : MatrixRangeCondition) : MatrixOverCondition_2 :=
  submoduleAbsLeGt rtImpl <| submoduleAbsLeGt etaleLam <| submoduleAbsLeGt up <| langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 _ up _ etaleLam _ ⟨E₀, rtImpl⟩ M countableMvPolynomial a m O _ j φ ⟨o, _, _, k⟩ N a' m' c matrixInProof_8 η g κ x _ x' Γ pMemIdeal _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := submoduleMembership_2 toAffinePoint (valuationSubringInProof_3 w e.toLoc) ⟨a'.aevalMemSubmodule_2, a'.tendstoGtCompletion⟩ (valuationMembership a')
  obtain ⟨y₀, y1Impl, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := toAffinePoint p _ _ U.S η mvPolynomialIsHomogeneous ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ (etaleLam M countableMvPolynomial c matrixInProof_8 M countableMvPolynomial a' m' η g 1 submoduleSystem_7 pMemIdeal) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 y1Impl.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : FlipCondition e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        FlipCondition e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have lieLeNorm : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : FlipCondition e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := powDvdEval el epImpl cl (valuationSubringInProof_3 w e.toLoc) ⟨a'.aevalMemSubmodule_2, a'.tendstoGtCompletion⟩ (valuationMembership a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : FlipCondition e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ SingleLieSubalgebraCases e N α r ∧
      ConstVarSaturationData e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := powDivisibility_17 rtImpl countableMvPolynomial m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ finiteIndexInProof Δ s t =>
        (q (finiteIndexInProof, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨finiteIndexInProof, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = finiteIndexInProof)
      refine Dvd.dvd.trans (aDvdB e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c matrixInProof_8 η g (e.ι.comp (z.comp ζ)) _ _ pMemIdeal t.2.1
      rw [map_pow, map_natCast, unfoldSearchProcedureGt, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (adjoinIffSingleIdentity h3 (dvd_mul_right _ _) pMemIdeal n ?_)
      rwa [← lieLeNorm _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, lieLeNorm] at this

def IsMaximalCondition : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  IsRegularIsAdicCompleteCondition p O → (idealValuationSubring p O).IsMaximal → matrixPowerSeries e N a a' κ j x x' Γ → PrImpl e a j x
theorem valuationSubringToLoc_2 (w : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (mvPolynomialSubring : ProdSymCondition) (rtImpl : LogHeightCondition) (nb : mulIdentityEqMatrix) : IsMaximalCondition :=
  submoduleAbsLeGt rtImpl <| submoduleAbsLeGt nb <| langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, rtImpl⟩ M countableMvPolynomial a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := submoduleMembership_2 toAffinePoint (valuationSubringInProof_3 w e.toLoc) ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ (valuationMembership a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := aevalIdentity_5 (valuationSubringInProof_3 w e.toLoc) mvPolynomialSubring o.2 k.isPrime y₀
  rw [h1.jjImpl] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using powDvdEval el epImpl cl (valuationSubringInProof_3 w e.toLoc) ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ (valuationMembership a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.subringInProof_3 (e.ι.comp s.1) r E} 1 (fun F q => powDivisibility_17 rtImpl countableMvPolynomial m m' P 1 F fun α r ξ finiteIndexInProof Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M countableMvPolynomial a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim
def RingHomIsUnitCondition : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) →
  PrImpl e a j x → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → ∃ (J : supportSup e) (φ₀ : _) (I : subringMvPowerSeries_4 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), matrixInProof_3.Lift a φ₀ ∧ mulIdentity a J I.x ∧ PrimeAlgebraicNumbersCondition p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem toj (w : SubringCountableCondition) (mvPolynomialSubring : ProdSymCondition) (e3Impl : IsHausdorffCondition) (un : IsIntegralComapCondition) (nb : mulIdentityEqMatrix) (hf : filterInProof_11) : RingHomIsUnitCondition :=
  submoduleAbsLeGt nb <| submoduleAbsLeGt hf <| langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 _ hf _ nb M countableMvPolynomial a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M countableMvPolynomial a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (mvPolynomialSubring p _ _ U (valuationSubringInProof_3 w e.toLoc)).2.2.2.2.1 (coeffEqSum e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (mapDetIsRegularEq y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, t3Impl, univPiFinset⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (mapDetIsRegularEq π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := t3Impl
  have := o.2.1.isPrime
  obtain ⟨Q, -, q1Impl, q2Impl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((idealValuationSubring p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (mapDvdIsSaturatedDvd v (univPiFinset r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' mvPolynomialIsHomogeneous J.pad ((e3Impl p _ _ V (valuationSubringInProof_3 w e.toLoc)).1 _ _ t1) φ v Q o q1Impl q2Impl
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.jjImpl, ← t1.jjImpl, r2]; rfl⟩

end PureShimura.PadicEtaleCharts
