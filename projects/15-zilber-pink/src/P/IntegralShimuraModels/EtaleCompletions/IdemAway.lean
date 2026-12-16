import P.IntegralShimuraModels.EtaleCompletions.AlgebraizeEtale

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.R
open PadicEtaleCharts.E IsLocalRing
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open MvPolynomial (eval₂Hom eval₂Hom_X' X)

variable {p n : ℕ} {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
theorem valuationEqOne_15 [IsDomain A] {e : Fin n → R} (c : CompleteOrthogonalIdempotents e) (x : R →+* A) : ∃ i, x (e i) = 1 := by
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((c.map x).complete ▸ one_ne_zero)
  exact ⟨i, (IsIdempotentElem.iff_eq_zero_or_one.1 ((c.map x).idem i)).resolve_left h⟩
theorem localizationAwayMap {J P : Ideal R} (a : P.IsPrime) {h : R} (n : h ∉ P) (l : J ≤ P) (m : ∀ x ∈ P, h * x ∈ J) :
    (J.map (algebraMap R (Localization.Away h))).IsPrime := by
  convert IsLocalization.isPrime_of_isPrime_disjoint (.powers h) (Localization.Away h) P a ((Ideal.disjoint_powers_iff_notMem h a.isRadical).2 n)
    using 1
  exact le_antisymm (Ideal.map_mono l) (Ideal.map_le_iff_le_comap.2 fun x q => Ideal.mem_comap.2 ((Ideal.unit_mul_mem_iff_mem _
    (IsLocalization.Away.algebraMap_isUnit h)).1 (map_mul (algebraMap R (Localization.Away h)) h x ▸ Ideal.mem_map_of_mem _ (m x q))))
theorem aevalIdentity_5 : IntermediateFieldGeneralType := fun n R _ t h p hp => by
  classical
  have : (I p ℤ).IsPrime := hp.elim (fun e => by simpa [I, e] using Ideal.isPrime_bot) fun a =>
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 a.ne_zero)).2 (Nat.prime_iff_prime_int.1 a)
  have := IsPrincipalIdealRing.of_surjective (mk (I p ℤ)) mk_surjective
  obtain ⟨-, m, e, e1, e2⟩ := isReducedCompleteOrthogonal (evalIffEtale.1 (idealQuotientMap (p := p) h))
  obtain ⟨-, m', f, f1, f2⟩ := isReducedCompleteOrthogonal h
  have : ∀ i, ∃ a, mk (I p R) a = e i ∧ submoduleCompletion p (algebraMap R (Localization.Away a) ∘ t) := fun i => by
    have := e2 i
    obtain ⟨a, ha⟩ := mk_surjective (e i)
    obtain ⟨j, b⟩ := valuationEqOne_15 f1 ((mk (span {1 - e i})).comp (mk (I p R)))
    have k : ∀ x ∈ span {1 - e i}, e i * x = 0 := fun x q => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 q
      rw [← mul_assoc, (e1.idem i).mul_one_sub_self, zero_mul]
    replace b : 1 - mk (I p R) (f j) ∈ span {1 - e i} := Ideal.Quotient.eq.1 b.symm
    have c : mk (I p R) (a * f j) = e i := by rw [map_mul, ha]; linear_combination -k _ b
    have d : a * f j ∉ (span {1 - e i}).comap (mk (I p R)) := fun q => this.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have := add_mem (Ideal.mem_span_singleton_self (1 - e i)) (Ideal.mem_comap.1 q)
      rwa [c, sub_add_cancel] at this))
    have d1 := localizationAwayMap (f2 j) (fun q => d ((Ideal.span_singleton_le_iff_mem (Ideal.comap (mk (I p R)) _)).2 b q)) bot_le fun x q => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 q
      rw [mul_assoc, ← mul_assoc (f j), (f1.idem j).mul_one_sub_self]; simp
    have d2 := localizationAwayMap (J := I p R) (this.comap _) d (fun x q => by simp [eq_zero_iff_mem.2 q]) fun x q =>
      eq_zero_iff_mem.1 (by rw [map_mul, c, k _ q])
    rw [Ideal.map_bot] at d1
    rw [idealMapSpanEq] at d2
    exact ⟨_, c, (etaleIff_2 h _).2 (RingHom.etale_algebraMap.2 inferInstance), IsDomain.of_bot_isPrime _, inferInstance⟩
  choose a a1 a2 using this
  refine ⟨Finset.univ.image a, Finset.forall_mem_image.2 fun i _ => ⟨subIff_22.1 (by rw [map_mul, a1, (e1.idem i).eq]), a2 i⟩, fun k _ _ x z => ?_⟩
  obtain ⟨y, rfl⟩ := cardEqAlgebraMap (mk (I p R)) mk_surjective x fun r q => zero_dvd_iff.1 (z ▸ map_dvd x (matrixIdentity_91.1 q))
  obtain ⟨i, b⟩ := valuationEqOne_15 e1 y
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (congrArg y (a1 i)).trans b⟩
theorem push : DimEvalCondition := fun n R _ t h p S R' A _ _ _ ψ ψ' J ξ finiteIndexInProof hp e _ m u c => by
  obtain ⟨Q, _, η, η', q1Impl, q2Impl, q3Impl, -, q4Impl, -⟩ := algebraizeAlgebraMap S R R' ψ ψ'
  obtain ⟨ζ, rfl, rfl⟩ := q4Impl A ξ finiteIndexInProof c
  obtain ⟨E, a, b⟩ := aevalIdentity_5 n Q (η ∘ t) ((etaleIff_2 h η).2 (q3Impl e)) p (.inr hp)
  obtain ⟨g, g1, g2⟩ := b (A ⧸ J) ((mk J).comp ζ) (by rw [map_natCast, valuationBound_7 m])
  have u : IsUnit (ζ g) := by simpa using u _ (Ideal.Quotient.eq.1 g2)
  let l := algebraMap Q (Localization.Away g)
  have z := IsLocalization.Away.lift_comp (S := Localization.Away g) g u
  refine ⟨_, _, l.comp η, l.comp η', IsLocalization.Away.lift g u, (a g g1).2, congrArg l.comp q1Impl, congrArg (·.comp η) z,
    congrArg (·.comp η') z, fun q => ?_⟩
  obtain ⟨k, s, e⟩ := IsLocalization.Away.surj g q
  refine ⟨l s, by rw [← RingHom.map_range, ← RingHom.map_range, ← Subring.map_sup, q2Impl]; exact ⟨s, trivial, rfl⟩, ?_⟩
  rw [← e, ← mul_one_sub]
  refine (Dvd.dvd.trans ?_ (one_sub_dvd_one_sub_pow _ k)).mul_left q
  rw [← (IsLocalization.Away.algebraMap_isUnit g).dvd_mul_left, mul_one_sub, ← map_mul, ← map_sub]
  exact natDegreeBound _ (dvd_sub_comm.1 (a g g1).1)
theorem linearIndependentIdentity : LocMeasureCondition_3 := fun F _ P S S' h h' _ _ e e' => by
  obtain ⟨Q, _, η, η', q1Impl, q2Impl, q3Impl, -, q4Impl, -⟩ := algebraizeAlgebraMap P S S' (Subring.inclusion h) (Subring.inclusion h')
  obtain ⟨m, m1, prodEqMul⟩ := q4Impl ↥(S ⊔ S') (Subring.inclusion le_sup_left) (Subring.inclusion le_sup_right) rfl
  have s : Function.Surjective m := fun y => by
    obtain ⟨q, e⟩ : y.1 ∈ ((S ⊔ S').subtype.comp m).range := sup_le (c := RingHom.range _)
      (fun a b => ⟨η ⟨a, b⟩, congrArg Subtype.val (DFunLike.congr_fun m1 _)⟩)
      (fun a b => ⟨η' ⟨a, b⟩, congrArg Subtype.val (DFunLike.congr_fun prodEqMul _)⟩) y.2
    exact ⟨q, Subtype.ext e⟩
  have E := etaleInProof_2 e (q3Impl e')
  obtain ⟨-, n, f, f1, f2⟩ := isReducedCompleteOrthogonal E
  obtain ⟨i, b⟩ := valuationEqOne_15 f1 m
  have k : span {1 - f i} = RingHom.ker m := evalEqZero_2 E (f2 i) (RingHom.ker_isPrime m) ((Ideal.span_singleton_le_iff_mem _).2 (by simp [b]))
    fun a q => by
      obtain rfl : a = 0 := Subtype.ext (congrArg (S ⊔ S').subtype ((DFunLike.congr_fun m1 _).symm.trans q))
      exact zero_mem _
  have : m.Etale := by
    algebraize [m]
    refine ⟨(Algebra.FormallyEtale.iff_of_surjective s).2 ?_, RingHom.FinitePresentation.of_surjective m s (k ▸ Submodule.fg_span_singleton _)⟩
    rw [RingHom.algebraMap_toAlgebra, ← k, IsIdempotentElem, Ideal.span_singleton_mul_span_singleton, (f1.idem i).one_sub.eq]
  refine ⟨m1 ▸ etaleInProof_2 (q3Impl e') this, fun R κ _ _ _ μ μ' x ε _ c c1 c2 => ?_⟩
  obtain ⟨ν, rfl, rfl⟩ := q4Impl R μ μ' c
  have a : ⊤ ≤ (x.comp ν).eqLocus (ε.comp m) := q2Impl ▸ sup_le (by rintro _ ⟨a, rfl⟩; exact DFunLike.congr_fun (m1 ▸ c1) a)
    (by rintro _ ⟨a, rfl⟩; exact DFunLike.congr_fun (prodEqMul ▸ c2) a)
  have d : ν (f i) = 1 := (IsIdempotentElem.iff_eq_zero_or_one.1 ((f1.idem i).map ν)).resolve_left fun z => by
    simpa [z, b] using show x (ν (f i)) = ε (m (f i)) from a trivial
  obtain ⟨g, rfl⟩ := cardEqAlgebraMap m s ν fun z q => (Ideal.span_singleton_le_iff_mem (RingHom.ker ν)).2 (by simp [d]) (k.ge q)
  exact ⟨g, m1 ▸ rfl, prodEqMul ▸ rfl⟩

theorem pts {φ : S →+* R} (h : φ.Etale) {k : Type} [Field k] [IsAlgClosed k] (x : S →+* k) {q : Ideal R} (a : q.IsPrime)
    (e : q.comap φ = RingHom.ker x) : ∃ y : R →+* k, y.comp φ = x ∧ RingHom.ker y = q := by
  have := RingHom.ker_isPrime x
  algebraize [φ]
  let := (Ideal.ResidueField.map _ q φ e.symm).toAlgebra
  let := (Ideal.ResidueField.lift (RingHom.ker x) x le_rfl fun s m => Ne.isUnit m).toAlgebra
  have : IsScalarTower S (RingHom.ker x).ResidueField q.ResidueField :=
    .of_algebraMap_eq fun s => (Ideal.ResidueField.map_algebraMap _ q φ e.symm s).symm
  have := Algebra.QuasiFinite.iff_of_isArtinianRing.1 (.of_restrictScalars S (RingHom.ker x).ResidueField q.ResidueField)
  let l : q.ResidueField →ₐ[(RingHom.ker x).ResidueField] k := IsAlgClosed.lift
  refine ⟨l.toRingHom.comp (algebraMap R _), RingHom.ext fun s => (congrArg l (Ideal.ResidueField.map_algebraMap _ q φ e.symm s).symm).trans
    ((l.commutes _).trans (Ideal.ResidueField.lift_algebraMap _ _ _ _ s)), ?_⟩
  rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 l.toRingHom.injective]
  exact q.ker_algebraMap_residueField
theorem xEqY_102 {φ : S →+* R} (h : φ.Etale) [IsDomain A] [Nontrivial B] (r : A →+* B) {x y : R →+* A} (e : x.comp φ = y.comp φ)
    (e' : ∀ s, r (x s) = r (y s)) : x = y := RingHom.ext fun s => by
  obtain ⟨_, a, b, c, d⟩ := inlEqOne φ h
  refine sub_eq_zero.1 ((mul_eq_zero.1 (d A x y e s)).resolve_left fun z => ?_)
  have := congrArg r z
  simp only [map_sum, map_mul, e'] at this
  simp only [← map_mul, ← map_sum, c, map_one, map_zero, one_ne_zero] at this
theorem ringHomKer_22 : RingHom.ker (PowerSeries.constantCoeff (R := A)) = span {PowerSeries.X} :=
  Ideal.ext fun _ => (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff).symm
theorem powerSeriesIdentity_41 {φ : S →+* R} (h : φ.Etale) (ε : S →+* PowerSeries A) (x : R →+* A) (e : x.comp φ = PowerSeries.constantCoeff.comp ε) :
    ∃ θ : R →+* PowerSeries A, (∀ a, PowerSeries.constantCoeff (θ a) = x a) ∧ θ.comp φ = ε :=
  evalIdentity_39 h _ PowerSeries.constantCoeff_surj (ringHomKer_22 (A := A) ▸ inferInstance) ε x e
theorem residueIdentity_4 {φ : S →+* R} (h : φ.Etale) {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K) (ε : S →+* V)
    (x : R →+* ResidueField V) (e : x.comp φ = (residue V).comp ε) : ∃! x' : R →+* V, x'.comp φ = ε ∧ (residue V).comp x' = x := by
  refine existsUnique_of_exists_of_unique ?_ fun x y a b => xEqY_102 h (residue V) (a.1.trans b.1.symm) (DFunLike.congr_fun (a.2.trans b.2.symm))
  obtain ⟨Q, _, η, η', q1Impl, -, q3Impl, -, q4Impl, -⟩ := algebraizeAlgebraMap S V R ε φ
  obtain ⟨ζ, z, rfl⟩ := q4Impl _ _ _ e.symm
  replace z : ∀ a, ζ (η a) = residue V a := DFunLike.congr_fun z
  have E := q3Impl h
  have := RingHom.ker_isPrime ζ
  obtain ⟨P, l, a, b⟩ : ∃ P ≤ RingHom.ker ζ, P.IsPrime ∧ ⊥ = P.comap η := by
    algebraize [η]
    obtain ⟨P, l, a, b⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := .under V (RingHom.ker ζ)) (RingHom.ker ζ) bot_le
    exact ⟨P, l, a, b.1⟩
  obtain ⟨y, y1Impl, rfl⟩ := pts E V.subtype a (b.symm.trans ((RingHom.injective_iff_ker_eq_bot _).1 V.subtype_injective).symm)
  replace y1Impl : ∀ a, y (η a) = a := DFunLike.congr_fun y1Impl
  have m : ∀ τ, y τ ∈ V := fun τ => by_contra fun q => by
    obtain ⟨c, d⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 (V.inv_mem_nonunits_iff.2 (.inr q))
    have : ζ (τ * η ⟨_, c⟩ - 1) = 0 := l (show y _ = 0 by
      rw [map_sub, map_mul, y1Impl, map_one, mul_inv_cancel₀ fun z : y τ = 0 => q (z ▸ zero_mem V), sub_self])
    simp [z, (residue_eq_zero_iff _).2 d] at this
  refine ⟨(y.codRestrict V m).comp η', RingHom.ext fun s => Subtype.ext ((congrArg y (DFunLike.congr_fun q1Impl s).symm).trans (y1Impl _)),
    RingHom.ext fun r => (z _).symm.trans ((RingHom.sub_mem_ker_iff _).1 (l ((RingHom.sub_mem_ker_iff _).2 (y1Impl _))))⟩
theorem residueEqZero_2 : EtaleValuationSubringCondition := fun _ _ _ _ _ h => ⟨residueIdentity_4 h, fun _ _ ε x e => (powerSeriesIdentity_41 h ε x e).imp fun _ => And.right⟩
theorem idealMembership_2 {g : A →+* B} (h : g.Etale) (f : B) (q : Ideal B) (a : q.IsPrime) (n : f ∉ q) : ∃ b, g b ∉ q ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] (x : A →+* k), x b ≠ 0 → ∃ y : B →+* k, y.comp g = x ∧ y f ≠ 0 := by
  algebraize [g]
  obtain ⟨_, ⟨b, rfl⟩, m, l⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_image_of_mem _ (show (⟨q, a⟩ : PrimeSpectrum B) ∈ (PrimeSpectrum.basicOpen f).1 from n))
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A) _ (PrimeSpectrum.basicOpen f).2)
  refine ⟨b, m, fun k _ _ x z => ?_⟩
  obtain ⟨Q, c, d⟩ := l (show ⟨_, RingHom.ker_isPrime x⟩ ∈ PrimeSpectrum.basicOpen b from z)
  obtain ⟨y, y1Impl, y2⟩ := pts h x Q.2 (congrArg PrimeSpectrum.asIdeal d)
  exact ⟨y, y1Impl, fun z => c (y2.le z)⟩
theorem evalEqFderiv : SubringCharZeroCondition := fun S ι _ R _ φ h => ⟨fun i => idealMembership_2 (h i), fun J c => by
  classical
  choose i q q1Impl q2Impl using fun m : {m : Ideal S // m.IsMaximal ∧ J ≤ m} => c m m.2.1 m.2.2
  choose b b1Impl b2Impl using fun m => idealMembership_2 (h (i m)) 1 (q m) (q1Impl m) ((Ideal.ne_top_iff_one _).1 (q1Impl m).ne_top)
  have : J ⊔ span (Set.range b) = ⊤ := by_contra fun n =>
    let ⟨m, a, l⟩ := Ideal.exists_le_maximal _ n
    b1Impl ⟨m, a, le_sup_left.trans l⟩ ((q2Impl _).ge (l (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))))
  obtain ⟨a, a1, d, d1, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  obtain ⟨u, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 d1
  refine ⟨u.support.image i, fun k _ _ x z => ?_⟩
  have := congrArg x e
  rw [map_add, z a a1, zero_add, map_one, Finsupp.sum, map_sum] at this
  obtain ⟨m, m1, prodEqMul⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this ▸ one_ne_zero)
  exact ⟨i m, Finset.mem_image_of_mem _ m1, (b2Impl m k x (right_ne_zero_of_mul (map_mul x _ _ ▸ prodEqMul))).imp fun _ => And.left⟩⟩

end PureShimura.IntegralAffineCharts.R
