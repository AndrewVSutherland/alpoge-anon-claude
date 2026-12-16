import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToLocDvdOfEq
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices MvPolynomial
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N M : ℕ} {κ : FlipCondition D.n (expAevalIdentity p)}
theorem etaleLamMatrix_2 (w : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (rtImpl : MvPolynomialTopCondition_22) (etaleLam : MvPolynomialTopCondition_136) (up : MvPolynomialTopCondition_108) : MvPolynomialTopCondition_33 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt rtImpl <| mvPolynomialDepGt etaleLam <| mvPolynomialDepGt up <| mvPolynomialTop fun D 𝒞 p _ e _ h3 _ up _ etaleLam _ ⟨E₀, rtImpl⟩ M countableMvPolynomial a m O _ j φ ⟨o, _, _, k⟩ N a' m' c matrixInProof_8 η g κ x _ x' Γ pMemIdeal _ _ _ P i f h => by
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
  rwa [ev, lieLeNorm] at this)
def MvPolynomialTopCondition_105 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  IsRegularIsAdicCompleteCondition p O → (idealValuationSubring p O).IsMaximal → matrixPowerSeries e N a a' κ j x x' Γ → PrImpl e a j x
theorem valuationSubringToLoc (w : SubringCountableCondition) (el : IdealIsAdicCompleteCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (mvPolynomialSubring : ProdSymCondition) (rtImpl : MvPolynomialTopCondition_22) (nb : MvPolynomialTopCondition_19) : MvPolynomialTopCondition_105 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt rtImpl <| mvPolynomialDepGt nb <| mvPolynomialTop fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, rtImpl⟩ M countableMvPolynomial a m a' m' N κ O _ j x x' Γ o k P => by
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
        (congrArg y hb).symm⟩⟩).elim)
def MvPolynomialTopCondition_168 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) →
  PrImpl e a j x → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) → ∃ (J : supportSup e) (φ₀ : _) (I : subringMvPowerSeries_4 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), matrixInProof_3.Lift a φ₀ ∧ mulIdentity a J I.x ∧ PrimeAlgebraicNumbersCondition p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem valuationSubringInProof_58 (w : SubringCountableCondition) (mvPolynomialSubring : ProdSymCondition) (e3Impl : IsHausdorffCondition) (un : IsIntegralComapCondition) (nb : MvPolynomialTopCondition_19) (hf : MvPolynomialTopCondition_116) : MvPolynomialTopCondition_168 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt nb <| mvPolynomialDepGt hf <| mvPolynomialTop fun D 𝒞 p _ e _ h3 _ hf _ nb M countableMvPolynomial a m O _ j φ x G k o P F u => by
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
    by rw [h1.jjImpl, ← t1.jjImpl, r2]; rfl⟩)
end PureShimura.PadicEtaleCharts
