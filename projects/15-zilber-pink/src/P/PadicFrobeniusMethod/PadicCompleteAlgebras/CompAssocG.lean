import P.PadicFrobeniusMethod.LocalFrobeniusData.SubmoduleSystem
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.YA
import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeJacobsonBotPad
import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsNilpotentExpEqSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open Lie (IsUnitCondition)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition)
open Ideal (mem_span_singleton)

section
variable {P : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop}
  {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → Prop}
theorem langSilvermanConjectureCanonical (h : ∀ D C p [Fact p.Prime] (e : padicAlgCl D C p), Top.CastAddCondition D → 3 < p → Q e) : SubgroupTopCondition_2 fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem submoduleAbsLeGt (h : SubgroupTopCondition_2 P) (k : SubgroupTopCondition_2 fun e _ => ∀ c, P e c → Q e) : SubgroupTopCondition_2 fun e _ => Q e := fun D C g s =>
  let ⟨c, _, h⟩ := h D C g s
  let ⟨c', _, k⟩ := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem singleEqAdd (s : PadicFrobenius.submoduleInProof_7) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem toE {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : CharZeroCondition_3 P) : SubgroupTopCondition_2 fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.tosubmoduleInProof_7).imp fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 u) l⟩
theorem toP {P : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop} (h : CharZeroLieRingCondition P) :
    CharZeroCondition_3 fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (singleEqAdd e.tosubmoduleInProof_7)⟩

variable {p : ℕ}
theorem valuationSubringInProof_3 (w : SubringCountableCondition) (e : Loc p) : valuationSubringInProof_5 p e.W := by
  obtain ⟨⟨-, h, m⟩, pa, -, -, -, ac, -⟩ := w.2 p e
  have m' : IsLocalRing.maximalIdeal e.W = idealValuationSubring p e.W :=
    m.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)))
  refine ⟨e.v.hp.1, pa, m' ▸ IsLocalRing.maximalIdeal.isMaximal _, fun f finsuppAntidiagIffDegree d => ?_⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (IsLocalRing.residue _)) (by rw [finsuppAntidiagIffDegree.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, m'] at ha
  exact ⟨a, mem_span_singleton.1 ha⟩
theorem injectiveInProof_9 (e : Loc p) : Function.Injective e.ι := fun _ _ h =>
  have := congrArg Subtype.val h
  Subtype.ext (Subtype.ext this)
theorem aDvdB (e : Loc p) {a b : e.W} (h : e.ι a ∣ e.ι b) : a ∣ b := by
  obtain ⟨w, h⟩ := h
  have h' := congrArg Subtype.val h
  by_cases z : a.1 = 0
  · rw [show a = 0 from Subtype.ext z, map_zero, zero_mul, map_eq_zero_iff _ (injectiveInProof_9 e)] at h
    exact h ▸ dvd_zero a
  refine ⟨⟨b.1 / a.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  change ((b.1 / a.1 : e.K) : ℂ) ∈ e.w.V
  rw [Subfield.coe_div, show (b.1 : ℂ) = a.1 * w from h', mul_div_cancel_left₀ _ fun u => z (Subtype.ext u)]
  exact w.2

section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : PadEtaleLamMvPolynomialMvPowerData p W m}
theorem isHausdorff (h : IsRegularIsAdicCompleteCondition p A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.2.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem isUnitInProof_2 (h : IsAdicComplete (idealValuationSubring p A) A) {a b : A} (u : IsUnit a) (k : (p : A) ∣ b - a) : IsUnit b := by
  have := u.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (mem_span_singleton.2 k)) u.unit⁻¹.1)
  rwa [mul_add, mul_left_comm, u.mul_val_inv, mul_one, mul_one, sub_add_cancel] at this
theorem isUnitInProof_3 (h : IsRegularIsAdicCompleteCondition p A) (m : (idealValuationSubring p A).IsMaximal) {a : A} (k : ¬ (p : A) ∣ a) : IsUnit a := by
  obtain ⟨b, c, u, e⟩ := m.exists_inv (mt mem_span_singleton.1 k)
  exact isUnit_of_mul_isUnit_right (isUnitInProof_2 h.2 isUnit_one (b := b * a) (by
    rw [← e, sub_add_cancel_left, dvd_neg]; exact mem_span_singleton.1 u))
theorem powerSeriesIff (f : A →+* B) {a : A} {i : ℕ} (h : (p : A) ^ i ∣ a) : (p : B) ^ i ∣ f a := by simpa using map_dvd f h
theorem mapDvdIsSaturatedDvd (f : A →+* B) {a : A} (h : (p : A) ∣ a) : (p : B) ∣ f a := by simpa using map_dvd f h
theorem powDvdA {f : A →+* B} (s : IsSaturatedImpl p f) (r : IsRegular (p : B)) (i : ℕ) : ∀ a, (p : B) ^ i ∣ f a → (p : A) ^ i ∣ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro a ⟨c, h⟩
    obtain ⟨a, rfl⟩ := s a ⟨p ^ i * c, by rw [h]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at h
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (ih a ⟨c, r.1 h⟩)
theorem injectiveInProof_19 {f : A →+* B} (s : IsSaturatedImpl p f) (h : IsRegularIsAdicCompleteCondition p A) (r : IsRegular (p : B)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun a z => isHausdorff h fun i => powDvdA s r i a (z ▸ dvd_zero _)
theorem isSaturated_4 (m : (idealValuationSubring p A).IsMaximal) (n : idealValuationSubring p B ≠ ⊤) (f : A →+* B) : IsSaturatedImpl p f := fun _ h => mem_span_singleton.1
  ((m.eq_of_le (Ideal.comap_ne_top f n) (PureShimura.FrobeniusLifts.atomBound f)).ge (mem_span_singleton.2 h))
theorem EtaleIdealCondition.comp {η : R →+* S} {θ : S →+* A} : EtaleIdealCondition p η → EtaleIdealCondition p θ → EtaleIdealCondition p (θ.comp η) := fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a c, by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, d, RingHom.comp_assoc]⟩
theorem ringHomInProof : EtaleIdealCondition p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem PrimeAlgebraicNumbersCondition.comp {φ ψ χ} {i : R →+* S} {k : S →+* A} (a : PrimeAlgebraicNumbersCondition p φ ψ i) (b : PrimeAlgebraicNumbersCondition p ψ χ k) : PrimeAlgebraicNumbersCondition p φ χ (k.comp i) :=
  ⟨b.1, b.2.1, b.2.2.1, by rw [← RingHom.comp_assoc, b.2.2.2.1, RingHom.comp_assoc, a.2.2.2.1, RingHom.comp_assoc],
    a.2.2.2.2.comp b.2.2.2.2⟩
theorem PrimeAlgebraicNumbersCondition.self {φ ψ} {i : R →+* S} (a : PrimeAlgebraicNumbersCondition p φ ψ i) : PrimeAlgebraicNumbersCondition p ψ ψ (RingHom.id S) := ⟨a.1, a.2.1, a.2.2.1, rfl, ringHomInProof⟩
theorem PrimeAlgebraicNumbersCondition.inrBound {φ ψ} {i : R →+* S} (o : PrimeAlgebraicNumbersCondition p φ φ (RingHom.id R)) (a : PrimeAlgebraicNumbersCondition p φ ψ i) : IsSaturatedImpl p i := isSaturated_4 o.2.1 a.2.1.ne_top i
abbrev PadEtaleLamMvPolynomialMvPowerData.up (U : PadEtaleLamMvPolynomialMvPowerData p W m) (i : U.S →+* B) (h : IsRegularIsAdicCompleteCondition p B) (k : EtaleIdealCondition p i) : PadEtaleLamMvPolynomialMvPowerData p W m :=
  ⟨B, i.comp U.j, fun l => i (U.t l), h, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ U.etaleLam.comp k⟩
theorem MvPolynomialIsHomogeneousCondition.idImpl : MvPolynomialIsHomogeneousCondition U U (RingHom.id _) := ⟨rfl, fun _ => rfl⟩
theorem MvPolynomialIsHomogeneousCondition.comp {π π'} (a : MvPolynomialIsHomogeneousCondition U V π) (b : MvPolynomialIsHomogeneousCondition V T π') : MvPolynomialIsHomogeneousCondition U T (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => (congrArg π' (a.2 i)).trans (b.2 i)⟩
theorem MvPolynomialIsHomogeneousCondition.jjImpl {π} (a : MvPolynomialIsHomogeneousCondition U V π) (z : V.S →+* A) : (z.comp π).comp U.j = z.comp V.j := by rw [RingHom.comp_assoc, a.1]
theorem PadEtaleLamMvPolynomialMvPowerData.MvPolynomialIsHomogeneousCondition_2.mono {𝒪 𝒪'} (h : U.MvPolynomialIsHomogeneousCondition_2 𝒪) (k : ∀ z ∈ U.mvPowerSeries_2, z ∈ 𝒪 → z ∈ 𝒪') : U.MvPolynomialIsHomogeneousCondition_2 𝒪' :=
  fun f u => h f fun z s o => u z s (k z s o)
variable (w : valuationSubringInProof_5 p W)
include w
theorem inlLeExp (zMod_11 : NontrivialIsSaturatedCondition) {𝒪} (h : U.MvPolynomialIsHomogeneousCondition_2 𝒪) {f g : U.S} (k : ∀ z ∈ U.mvPowerSeries_2, z ∈ 𝒪 → z f = z g) : f = g :=
  sub_eq_zero.1 (isHausdorff U.pad fun l => (zMod_11 p W m U w).1 𝒪 h l _ fun z s o => by rw [map_sub, k z s o, sub_self]; exact dvd_zero _)
theorem padicIntIffAlgebraMap (zMod_11 : NontrivialIsSaturatedCondition) {𝒪} (h : U.MvPolynomialIsHomogeneousCondition_2 𝒪) {a b : Type} {f g : Matrix a b U.S} (k : ∀ z ∈ U.mvPowerSeries_2, z ∈ 𝒪 → f.map z = g.map z) : f = g :=
  Matrix.ext fun i j => inlLeExp w zMod_11 h fun z s o => congrFun₂ (k z s o) i j
theorem prodIdentity_2 (toAffinePoint : PrimeMatrixCondition) (mvPolynomialSubring : IsHausdorffCondition) {π π'} (a : MvPolynomialIsHomogeneousCondition U V π) (b : MvPolynomialIsHomogeneousCondition U V' π') : ∃ (T : PadEtaleLamMvPolynomialMvPowerData p W m) (ρ : _) (ρ' : _), MvPolynomialIsHomogeneousCondition V T ρ ∧ MvPolynomialIsHomogeneousCondition V' T ρ' ∧
    ρ'.comp π' = ρ.comp π ∧ ∀ (A : Type) [CommRing A] (u : V.S →+* A) (v : V'.S →+* A), IsAdicComplete (idealValuationSubring p A) A →
      v.comp π' = u.comp π → ∃ z : T.S →+* A, z.comp ρ = u ∧ z.comp ρ' = v := by
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := toAffinePoint p _ _ V.S π' w.1 V'.pad ((mvPolynomialSubring p W m U w).1 _ _ b) π V.pad.1
  exact ⟨V.up i h1 h2, i, y, ⟨rfl, fun _ => rfl⟩, ⟨(b.jjImpl y).symm.trans ((congrArg (RingHom.comp · U.j) h3).trans (a.jjImpl i)), fun l =>
    (congrArg y (b.2 l)).symm.trans ((DFunLike.congr_fun h3 _).trans (congrArg i (a.2 l)))⟩, h3, fun A _ u v c e => (h4 A u v c e).exists⟩
theorem aevalIdentity_5 (mvPolynomialSubring : ProdSymCondition) (c : IsAdicComplete (idealValuationSubring p A) A) (q : (idealValuationSubring p A).IsPrime) (z : U.S →+* A) :
    ∃ (V : PadEtaleLamMvPolynomialMvPowerData p W m) (π : _) (z' : V.S →+* A), MvPolynomialIsHomogeneousCondition U V π ∧ V.TrdegOverCondition ∧ z'.comp π = z := by
  obtain ⟨-, -, -, -, lo, n, ε, o, pr⟩ := mvPolynomialSubring p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ idealValuationSubring p A := not_forall.1 fun h => q.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := lo (ε i)
  obtain ⟨z', e, -⟩ := h5 A z c (isUnitInProof_2 c isUnit_one (mem_span_singleton.1 ((q.mem_or_mem (by
    rw [mul_sub, ← map_mul, (o.idem i).eq, mul_one, sub_self]; exact zero_mem _)).resolve_left hi)))
  have e1 : π (ε i) = 1 := h2.mul_left_cancel (by rw [← map_mul, (o.idem i).eq, mul_one])
  have l : Ideal.span {(p : U.S), 1 - ε i} ≤ (idealValuationSubring p V.S).comap π := Ideal.span_le.2 (by
    rintro _ (rfl | rfl) <;> simp [e1, Ideal.mem_span_singleton_self])
  simp only [e1, one_pow, one_mul, ← mem_span_singleton] at h3 h4
  refine ⟨V, π, z', h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (map_one z' ▸ PureShimura.FrobeniusLifts.atomBound z' ((Ideal.eq_top_iff_one _).1 t))),
    fun {a b} h => ?_⟩, e⟩
  obtain ⟨a', -, ha⟩ := h3 a
  obtain ⟨b', -, hb⟩ := h3 b
  obtain ⟨k, hk⟩ := h4 (a' * b') (by
    convert sub_mem (sub_mem h (Ideal.mul_mem_right b _ ha)) (Ideal.mul_mem_left _ (π a') hb) using 1
    rw [map_mul]; ring)
  have s : ∀ {A : Type} [CommRing A] {I : Ideal A} {a b : A}, a - b ∈ I → b ∈ I → a ∈ I := fun h k => (Submodule.sub_mem_iff_left _ k).1 h
  exact ((pr i).mem_or_mem (((pr i).mem_or_mem (Ideal.span_mono (by simp) hk)).resolve_left fun u => (pr i).ne_top
    ((Ideal.eq_top_iff_one _).2 (s (Ideal.subset_span (Or.inr rfl)) ((pr i).mem_of_pow_mem _ u))))).imp
    (fun u => s ha (l u)) fun u => s hb (l u)
end

section
variable {n l m m' : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {g g' G G' G'' : FlipCondition n A} {φ : A →+* A}
theorem coeffGt (h : IsUnitCondition H.L g) : DerivationSubmoduleDiagonalCondition H ⊤ g := ⟨h, fun _ _ _ => AddSubgroup.mem_top _⟩
theorem isUnitDet (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem ringHomCompAssoc {x : R →+* A} {ψ} {z : A →+* B} (h : repEqZero p H a φ x G) (e : z.comp φ = ψ.comp z) : repEqZero p H a ψ (z.comp x) (G.map z) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := PureShimura.FrobeniusLifts.elimMono_2 z (PureShimura.FrobeniusLifts.atomBound z) t
  rw [← RingHom.comp_assoc x φ, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem matrixMapMul {ψ} {z : A →+* B} (h : CommuteIsHomogeneousCondition φ G G' g) (e : z.comp φ = ψ.comp z) : CommuteIsHomogeneousCondition ψ (G.map z) (G'.map z) (g.map z) := by
  rw [CommuteIsHomogeneousCondition, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, e, RingHom.coe_comp]
theorem gInProof (h : CommuteIsHomogeneousCondition φ G G' g) (k : CommuteIsHomogeneousCondition φ G' G'' g') : CommuteIsHomogeneousCondition φ G G'' (g' * g) := by
  rw [CommuteIsHomogeneousCondition, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem mulNonsingInvCancelRightMulAssoc (u : IsUnit g) (h : CommuteIsHomogeneousCondition φ G G' g) : CommuteIsHomogeneousCondition φ G' G g⁻¹ := by
  rw [CommuteIsHomogeneousCondition, ← mul_nonsing_inv_cancel_right g G' (isUnitDet u), h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (isUnitDet u),
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem nonsingInvMulMulNonsingInv {d x y} (u : IsUnit g) (h : MvPowerSeriesLiftCondition H a b d x y g) : MvPowerSeriesLiftCondition H b a d y x g⁻¹ := by
  have e := PureShimura.FrobeniusLifts.addSubgroupLam.mulEqAdd_6 d g⁻¹ g
  have i := nonsing_inv_mul _ (isUnitDet u)
  have j := mul_nonsing_inv _ (isUnitDet u)
  rw [i, show (1 : FlipCondition n A).map d = 0 from Matrix.ext fun i j => by simp [one_apply, apply_ite d]] at e
  unfold MvPowerSeriesLiftCondition at h ⊢
  generalize ad H.L A _ = s at h ⊢
  generalize ad H.L A _ = t at h ⊢
  linear_combination (norm := noncomm_ring) i * s * g⁻¹ - e * g⁻¹ - g⁻¹ * h * g⁻¹ - (g⁻¹.map d + g⁻¹ * t) * j
theorem diagonalInProof (d : Fin n → A) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem nonsingInvMulCancelRightKerRange (u : IsUnit g) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G') (h : CommuteIsHomogeneousCondition φ G G' g) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G := by
  rw [← nonsing_inv_mul_cancel_right g G (isUnitDet u), mulNonsingInvCancelRightMulAssoc u h]
  exact mulEqSubmodule (mulEqSubmodule (kerRange (insertDistinct f (isUnitDet u)) φ) f') f
theorem gEqDiagonal {S : Subring A} (h : g ∈ ChevalleyGroups.T H S) : ∃ d, g = diagonal d := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨ν, u, -, -, rfl⟩ := h; exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨d, rfl⟩ := a; obtain ⟨d', rfl⟩ := b; exact ⟨_, diagonal_mul_diagonal d d'⟩
theorem diagonalMapMapZeroEq (f : A →+* B) (N : ℕ) (ν) : (sumSubDistribSubEqAddNegGt p H μ N ν A).map f = sumSubDistribSubEqAddNegGt p H μ N ν B := by
  rw [sumSubDistribSubEqAddNegGt, diagonal_map (map_zero f)]; simp [sumSubDistribSubEqAddNegGt]
theorem mapDetIsRegularEq (f : A →+* B) : coeffEqSum H μ (G.map f) = f (coeffEqSum H μ G) := (f.map_det _).symm
theorem isUnitInProof_4 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) (h : submoduleInProof_38 p H μ ⊤ G) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G) : IsUnit (coeffEqSum H μ G) := by
  obtain ⟨g, a, rfl⟩ := h
  have f' := insertDistinct (fun i j l => (r.pow _).1 (((diagonal_mul _ g i j).symm.trans (f i j l)).trans (mul_zero _).symm)) (analyticAtGtDet a)
  refine isUnit_det_of_right_inverse (B := g⁻¹.submatrix Subtype.val Subtype.val) (Matrix.ext fun i j => ?_)
  rw [← submatrix_one _ Subtype.val_injective, ← mul_nonsing_inv g (analyticAtGtDet a), submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1), Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by
      rw [f' k j (j.2.symm ▸ (abs_le.1 (w k)).2.lt_of_ne k.2), mul_zero], add_zero]
  simp [derivationSubmodule, i.2]
end

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {α β : FlipCondition D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'} {κ : FlipCondition D.n (expAevalIdentity p)} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem mulIdentity_33 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : padicIntDistinct e (g * h) = padicIntDistinct e g * padicIntDistinct e h :=
  Matrix.map_mul (f := e.w.V.subtype.comp e.ι)
theorem unfoldSearchProcedureGt (z : A →+* B) (j x x' Γ f) : z (val e a a' j x x' Γ f) = val e a a' (z.comp j) (z.comp x) (z.comp x') (Γ.map z) f :=
  (MvPolynomial.hom_eval₂ f j z _).trans (congrArg (f.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl)))
theorem matIdentity (h : ∀ x ∈ e.𝔱, α *ᵥ x = x) : algebraicIndependentEqZero α D.y₀ = D.y₀ := (Submodule.span_le (p := LinearMap.eqLocus
    (α.map (Rat.cast : ℚ → ℝ)).mulVecLin LinearMap.id)).2 (by
  rintro _ ⟨x, u, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm.trans (congrArg _ (congrFun (h x u) i))) e.factorialBound.1.2.2
theorem valueEqZero_259 (h : DenEqvCondition D D d α) {x : MatrixMvPolynomialCondition D.n ℂ} (c : ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) : ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ idealEqFinrank α *ᵥ x = 0 := fun y u => by
  have i := c _ ((addIff h).2.1.2 y u)
  have k : ∀ z, idealEqFinrank α * ad D.L ℂ z = ad D.L ℂ (idealEqFinrank α *ᵥ z) * idealEqFinrank α := B.mapMatrixInProof (Rat.castHom ℂ) h.2.1.1
  have t : idealEqFinrank α⁻¹ *ᵥ comapIdentity y = comapIdentity (algebraicIndependentEqZero α⁻¹ y) := funext fun i => by simp [idealEqFinrank, algebraicIndependentEqZero, comapIdentity, mulVec, dotProduct]
  rw [Dt.ofRealIdentity_2, ← one_mulVec (comapIdentity y), ← mulEqOne_7 h, ← mulVec_mulVec, mulVec_mulVec x, ← k, ← mulVec_mulVec, t]
  exact (congrArg _ i).trans (mulVec_zero _)
theorem mulVecMulVecSubmoduleSystem (h : DenEqvCondition D D d β) (u : DisjointRenamingCondition e.w D α) (v : DisjointRenamingCondition e.w D β) : DisjointRenamingCondition e.w D (α * β) := fun x c => by
  rw [castEqMatrix, ← mulVec_mulVec]
  exact (v x c).trans (u _ (valueEqZero_259 h c))
theorem sumMemMulMem_3 (h : PIntegralAutomorphism D p β) : DisjointRenamingCondition e.w D β := by
  obtain ⟨d, c, h⟩ := h
  have k : ∀ β, DenEqvCondition D D d β → ∀ x : MatrixMvPolynomialCondition D.n ℂ, (∀ i, x i ∈ e.w.V) → ∀ i, (idealEqFinrank β *ᵥ x) i ∈ e.w.V := fun β h x u i =>
    show ∑ j, idealEqFinrank β i j * x j ∈ e.w.V from sum_mem fun j _ => mul_mem (by
      obtain ⟨Z, z⟩ := (addIff_2.1 h).2.2.2.2.1
      obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom e.w.V)
      obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
        e.w.lt.ne (by simpa using (e.w.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
      have q' : (w : ℂ) * d = 1 := by simpa using congrArg e.w.V.subtype q
      have z' : (Z i j : ℂ) = d * β i j := by exact_mod_cast (congrFun₂ z i j : (Z i j : ℚ) = d * β i j)
      rw [show idealEqFinrank β i j = w * Z i j by rw [z', ← mul_assoc, q', one_mul]; rfl]
      exact mul_mem w.2 (intCast_mem _ _)) (u j)
  exact fun x _ => ⟨k β h x, fun u => by simpa only [mulVec_mulVec, mulEqOne_15 h, one_mulVec] using k _ (addIff h) _ u⟩
theorem coprimeOneLeftSucc (h : DenEqvCondition D D d α) (u : DisjointRenamingCondition e.w D α) (N : ℕ) : DenEqvCondition D D (d ^ N) (α ^ N) ∧ DisjointRenamingCondition e.w D (α ^ N) := by
  induction N with
  | zero => exact ⟨botLtIdentity, sumMemMulMem_3 ⟨1, Nat.coprime_one_left p, botLtIdentity⟩⟩
  | succ N ih => rw [pow_succ, pow_succ]; exact ⟨mulApplyOfRealAdd ih.1 h, mulVecMulVecSubmoduleSystem h ih.2 u⟩
theorem mulIdentityMatIdentityEq {β' τ h} (k : matrixInProof_3.DimFinrankCondition e.w e.𝔱 3 h τ) (u : α * β = β' * (τ * e.δ ^ N)) : algebraicIndependentEqZero α (algebraicIndependentEqZero β D.y₀) = algebraicIndependentEqZero β' D.y₀ := by
  rw [← mulIdentity_6, u, mulIdentity_6, matIdentity (e := e) fun x m => ?_]
  rw [← mulVec_mulVec, show e.δ ^ N *ᵥ x = x from N.rec (one_mulVec x) fun N ih => by
    rw [pow_succ, ← mulVec_mulVec, e.oneLtLog.mulEqPow_2.2.1 x m, ih], k.2.1 x m]
theorem oneMulMulAssocMap {γ : memPts D.n} (g : γ ∈ D.subMembership L) : SingleLieSubalgebraCases e N α y → SingleLieSubalgebraCases e N (algebraMapIffMul γ * α) y := fun ⟨d, β, β', τ, h, a, b, c, r⟩ =>
  ⟨d, β, algebraMapIffMul γ * β', τ, h, a, b, one_mul d ▸ mulApplyOfRealAdd (subMembershipAddIff g) c, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, by
    rw [mul_assoc, r.2.2.2.2.2, mul_assoc]⟩
theorem submonoidClosure {E₀ M} {a a' : MvPolynomialTotalDegreeCondition e (3 * M)} {ξ finiteIndexInProof Γ} (r : SubmoduleMatrixCondition e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) (o : SingleLieSubalgebraCases e N α y)
    (t : ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) : DisjointRenamingCondition e.w D α ∧ ∃ x x' ε ε' ν, ∃ s ∈ EvalMeasurableSetCondition e, ξ = e.ι.comp x ∧ finiteIndexInProof = e.ι.comp x' ∧
      (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧ Γ = (ε'⁻¹ * (s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * ε)).map e.ι ∧
      (IsUnitCondition e.H.L ε ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε ∧ ∀ G, MatrixLiftCondition e a e.toRingHomSubtype x G → CommuteIsHomogeneousCondition e.toRingHomSubtype G (derivationSubmodule p e.H e.μ e.W) ε) ∧
      IsUnitCondition e.H.L ε' ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε' ∧ ∀ G, MatrixLiftCondition e a' e.toRingHomSubtype x' G → CommuteIsHomogeneousCondition e.toRingHomSubtype G (derivationSubmodule p e.H e.μ e.W) ε' := by
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩ := o
  obtain ⟨-, -, E, E', u, u', w⟩ := t
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := r
  obtain ⟨q, ν, s, hs, l, v⟩ := f.ty1 N τ ⟨h, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩
  obtain ⟨x, ε, e1, e2, e3Impl, e4, e5⟩ := r M c a m β ξ E ⟨d, cd, hb⟩ u
  obtain ⟨x', ε', f1, f2, f3Impl, f4, f5⟩ := r M c a' m' β' finiteIndexInProof E' ⟨d, cd, hb'⟩ (mulIdentityMatIdentityEq oneMemPow powBoundInProof_18 ▸ u')
  have k := coprimeOneLeftSucc f.del.1 f.del.2 N
  refine ⟨?_, x, x', ε, ε', ν, s, hs, e1, f1, l, Matrix.map_injective e.w.V.subtype_injective (gIdentity u ?_), ⟨e2, e3Impl, e5⟩, f2, f3Impl, f5⟩
  · rw [← mul_one α, ← mulEqOne_3 hb, ← mul_assoc, powBoundInProof_18]
    exact mulVecMulVecSubmoduleSystem (addIff hb) (mulVecMulVecSubmoduleSystem (mulApplyOfRealAdd powBoundInProof k.1) (sumMemMulMem_3 ⟨d, cd, hb'⟩) (mulVecMulVecSubmoduleSystem k.1 q k.2)) (sumMemMulMem_3 ⟨d, cd, addIff hb⟩)
  obtain ⟨t, rfl⟩ := gEqDiagonal ht
  obtain ⟨s, rfl⟩ := gEqDiagonal hs.1
  have cm : diagonal t * padicIntDistinct e (diagonal s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) = padicIntDistinct e (diagonal s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) * diagonal t := by
    rw [sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, show padicIntDistinct e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : padicIntDistinct e ε'⁻¹ * padicIntDistinct e ε' = 1 := by
    rw [← mulIdentity_33, nonsing_inv_mul _ (isUnitDet f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = padicIntDistinct e _ * E
  rw [← w, ← mul_one α, ← mulEqOne_3 hb, ← mul_assoc, powBoundInProof_18, ← Matrix.one_mul E', ← i, castEqMatrix, castEqMatrix, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), f4, Matrix.mul_assoc _ (padicIntDistinct e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, mulIdentity_33 _ F, ← Matrix.mul_assoc _ _ (padicIntDistinct e F), cm, Matrix.mul_assoc _ _ (padicIntDistinct e F), ← e4, mulIdentity_33 ε'⁻¹, mulIdentity_33 _ ε]
  simp only [Matrix.mul_assoc, mulEqOne_7 hb, Matrix.mul_one]
theorem subringEqSubtype_2 (h3 : 3 < p) (l : 3 ∣ L) {η g ξ E} (o : Over a b η g α) (h : a.subringInProof_3 ξ y E) :
    ∃ E', b.subringInProof_3 (ξ.comp η) (algebraicIndependentEqZero α y) E' ∧ E' * idealEqFinrank α = (g.1.map ξ).map e.w.V.subtype * E := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 ξ y E h
  rw [eIdentity_3 h3 l u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem isUnitOneSmul_2 {η g} (o : Over a b η g α) : IsUnitCondition e.H.L g.1 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g.1 :=
  ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun i j h => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]
    omega)⟩
theorem valuationBoundFlatMap {η g φ} (k : (e.subMemSubmodule a φ).SubringLamCondition p e.H e.μ ⊤) (o : Over a b η g α) (h : IsRegularIsAdicCompleteCondition p A) (x : a.R →+* A) :
    dualNumber a b x (x.comp η) (g.1.map x) := fun _ φ' d =>
  have := h.2
  (PureShimura.FrobeniusLifts.valuationBound_17 k).flat_map (b := e.subMemSubmodule b φ') (Ideal.mem_span_singleton_self _) (fun i => by
    have := o.1 i
    rw [← e.hH.2.1] at this
    simpa [MvPowerSeriesLiftCondition, padicAlgCl.subMemSubmodule, a.dt, ite_smul] using this) d

end PureShimura.PadicEtaleCharts
