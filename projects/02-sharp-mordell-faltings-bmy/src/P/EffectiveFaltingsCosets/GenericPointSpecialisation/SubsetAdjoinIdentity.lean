module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ArithmeticAction
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.RestrictScalarsSpecialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory
open NumberField MvPolynomial LogForms
variable (S : UltrafilterTendstoTendstoCharZero) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem aevalIdentity_169 {A B : Type} [CommRing A] [Algebra S.E A] [CommRing B] [Algebra S.k B] [Algebra S.E B]
    [IsScalarTower S.k S.E B] (f : A →ₐ[S.E] B) (z w : Fin (S.r + 1) → A) (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    f (aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) p)) =
      aeval (Sum.elim (fun l => f (z l)) fun l => f (w l)) p := by
  have e : (fun s => f (Sum.elim z w s)) = Sum.elim (fun l => f (z l)) fun l => f (w l) := by
    funext s
    cases s <;> rfl
  rw [← CharZeroMvPolynomialCondition.aevalIdentity_21, aeval_map_algebraMap, e]

theorem realEqCell {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.Point K × S.G.Point L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.SrcCompatAevalIffTgtData (fun l => i (z l)) ∧ p.SrcCompatAevalIffTgtData fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  let s : Set (S.G.Point K × S.G.Point L) :=
    {x | ∃ z : Fin (S.r + 1) → A, x.1.SrcCompatAevalIffTgtData (fun l => i (z l)) ∧ x.2.SrcCompatAevalIffTgtData fun l => φ (z l)}
  have hc : ∀ c, (S.const K c, S.const L c) ∈ s := by
    intro c
    refine ⟨fun l => algebraMap S.E A (c.1.rep l), ?_, ?_⟩
    · have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (Point.repInProof c)
      simpa [UltrafilterTendstoTendstoCharZero.const, AlgHom.commutes] using this
    · have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (Point.repInProof c)
      simpa [UltrafilterTendstoTendstoCharZero.const, AlgHom.commutes] using this
  have hsub : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ s := by
    rintro ⟨P, p⟩ ⟨z, hPz, hpz⟩ ⟨Q, q⟩ ⟨w, hAevalEqZero_2, hqw⟩
    obtain ⟨j, l, hjl⟩ := S.G.complete L p q _ _ hpz hqw
    let v : Fin (S.r + 1) → A := fun m => aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) (S.G.law j m))
    have hNeInProof : aeval (Sum.elim (fun l => i (z l)) fun l => i (w l)) (S.G.law j l) ≠ 0 := by
      rw [← aevalIdentity_169]
      intro h0
      apply hjl
      rw [← aevalIdentity_169, hi (h0.trans (map_zero i).symm), map_zero]
    refine ⟨v, ?_, ?_⟩
    · have := S.G.sound K P Q _ _ hPz hAevalEqZero_2 j l hNeInProof
      simp only [← aevalIdentity_169] at this
      exact this
    · have := S.G.sound L p q _ _ hpz hqw j l hjl
      simp only [← aevalIdentity_169] at this
      exact this
  refine ⟨AddSubgroup.ofSub s ⟨_, hc 0⟩ fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub x hx y hy,
    fun P p => Iff.rfl, hc⟩

private theorem existsAddSubgroupPoint_2 {P : S.G.Point K} {p : S.G.Point L} (h : P.Specialises S.E p) :
    ∃ J : AddSubgroup (S.G.Point K × S.G.Point L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises S.E q := by
  obtain ⟨b, ξ, x, homogeneousInProof_2, hpx, -, -, hs⟩ := h.exists_etaleChart S.homogeneous
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, hJImpl, hc⟩ := realEqCell S A.val Subtype.val_injective φ
  refine ⟨J, (hJImpl P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, homogeneousInProof_2, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (hJImpl Q q).1 hQ
    exact Point.specialisesInProof A.val Subtype.val_injective φ z h1 h2

theorem specialisesInProof_6 {P : S.G.Point K} {p : S.G.Point L} (h : P.Specialises S.E p) (n : ℤ) :
    (n • P).Specialises S.E (n • p) := by
  obtain ⟨J, hP, -, hJImpl⟩ := existsAddSubgroupPoint_2 S h
  exact hJImpl _ _ (J.zsmul_mem hP n)

theorem constSpecialises {P : S.G.Point K} {p : S.G.Point L} (h : P.Specialises S.E p) (c : S.G.Point S.E) :
    (P + S.const K c).Specialises S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, hJImpl⟩ := existsAddSubgroupPoint_2 S h
  exact hJImpl _ _ (J.add_mem hP (hc c))

private theorem aevalIff_19 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.Point M}
    {x y : Fin (S.r + 1) → M} (hx : P.SrcCompatAevalIffTgtData x) (hy : P.SrcCompatAevalIffTgtData y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.existsAlgebraMapRange hy
  rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem supportMatrixIffSpecialises (P : S.G.Point K) (δ : S.G.Point L) :
    S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix P) δ ↔ P.Specialises S.E δ := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨fun h q e hq h0 => h q e hq fun p hp => hp q e hq h0, fun hNatDegreeIdentity_4 q e hq hvan => hNatDegreeIdentity_4 q e hq ?_⟩
  obtain ⟨o, ξ, ho, hξ⟩ := Point.existsPointSmul S.homogeneous P
  rw [aevalIff_19 S (Point.repInProof P) hξ hq]
  let I := RingHom.ker (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K)
  have hmem : q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    intro x hx
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [I, ho.2.1])
      simpa [sub_eq_zero] using this
    have hρ : ∀ i, aeval x (S.ρ i) = 0 := fun i => by
      have := hx (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i))
        (by simp only [I, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_map_algebraMap]; exact ho.2.2 i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := Point.existsPoint S.homogeneous hρ ⟨o, ho.1, by rw [hxo]; exact one_ne_zero⟩
    have hPp : P.Specialises S.E p :=
      (Point.aevalEqZero_5 hξ hp ho.2.1 hxo).2 fun q' hq' => hx q' hq'
    exact (aevalIff_19 S (Point.repInProof p) hp hq).1 (hvan p hPp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have : (aeval ξ q) ^ n = 0 := by
    rw [← map_pow]
    exact hn
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem generatesEqP (P : S.G.Point K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.Point K₀),
    S.GeneratesInProof P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  obtain ⟨o, ξ, ho, hP⟩ := Point.existsPointSmul S.homogeneous P
  let K₀ := IntermediateField.adjoin S.E (Set.range ξ)
  let mvPolynomialInProof_1018 : Fin (S.r + 1) → K₀ := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have hONonneg_3 : S.ω.AevalCondition o mvPolynomialInProof_1018 := by
    refine ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.val_injective ?_⟩
    have := CharZeroMvPolynomialCondition.aevalIdentity_21 (K₀.val.restrictScalars S.k) mvPolynomialInProof_1018 (S.ρ i)
    exact this.symm.trans (ho.2.2 i)
  obtain ⟨P₀, hP₀⟩ := Point.existsPoint (ω := S.ω) S.homogeneous hONonneg_3.2.2 ⟨o, ho.1, by rw [hONonneg_3.2.1]; exact one_ne_zero⟩
  refine ⟨K₀, P₀, ⟨o, mvPolynomialInProof_1018, hONonneg_3, hP₀, ?_⟩, Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ hP₀) hP⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem GeneratesInProof.intermediateFieldEqTop {P : S.G.Point K} (h : S.GeneratesInProof P) {ξ : Fin (S.r + 1) → K} (hξ : P.SrcCompatAevalIffTgtData ξ) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  obtain ⟨o, η, ho, hη, htop⟩ := h
  obtain ⟨u, hu, hByIdentity_6⟩ := hξ.existsAlgebraMapRange hη
  have hu' : u = (ξ o)⁻¹ := by
    have := congrFun hByIdentity_6 o
    simp only [ho.2.1, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  rw [hByIdentity_6, Pi.smul_apply, smul_eq_mul, hu']
  exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩))
    (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)

theorem supportMatrixIdentity (f : K →ₐ[S.E] L) (P : S.G.Point K) :
    S.supportMatrix (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.supportMatrix P := by
  have h1 : P.Specialises S.E (S.G.map S.homogeneous (f.restrictScalars S.k) P) :=
    Point.specialisesInProof (AlgHom.id S.E K) Function.injective_id f P.1.rep (Point.repInProof P)
      (S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof P))
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) P).Specialises S.E P :=
    Point.specialisesInProof f f.toRingHom.injective (AlgHom.id S.E K) P.1.rep
      (S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof P)) (Point.repInProof P)
  ext p
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

theorem GeneratesInProof.fEqG_9 {P : S.G.Point K} (h : S.GeneratesInProof P) {f g : K →ₐ[S.E] L}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have h1 := S.G.pointGtHIdentityGt S.homogeneous (f.restrictScalars S.k) hξ
  have h2 := S.G.pointGtHIdentityGt S.homogeneous (g.restrictScalars S.k) hξ
  rw [hfg] at h1
  obtain ⟨u, -, he⟩ := h1.existsAlgebraMapRange h2
  have hu : u = 1 := by
    have := congrFun he o
    simp only [ho.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  have hHomogeneous_15 : ∀ l, f (ξ l) = g (ξ l) := fun l => by
    have := congrFun he l
    simp only [hu, one_smul] at this
    exact this.symm
  have hle : Algebra.adjoin S.E (Set.range ξ) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hHomogeneous_15 l
  ext z
  have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [map_div₀, map_div₀, (hle ha : f a = g a), (hle hb : f b = g b)]

theorem GeneratesInProof.subsetAdjoinIdentity {P : S.G.Point K} (h : S.GeneratesInProof P) {Q : S.G.Point L} (hPQ : P.Specialises S.E Q)
    (hQP : Q.Specialises S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have hy0 : Q.1.rep o ≠ 0 := hQP.lamNeZero (Point.repInProof Q) hξ (by rw [ho.2.1]; exact one_ne_zero)
  let y := (Q.1.rep o)⁻¹ • Q.1.rep
  have complexInProof_11 : Q.SrcCompatAevalIffTgtData y := (Point.repInProof Q).smul (inv_ne_zero hy0)
  have hyo : y o = 1 := by simp [y, hy0]
  have h1 := (Point.aevalEqZero_5 hξ complexInProof_11 ho.2.1 hyo).1 hPQ
  have h2 := (Point.aevalEqZero_5 complexInProof_11 hξ hyo ho.2.1).1 hQP
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) ξ y h1
  let T := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  let gen : Fin (S.r + 1) → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have hmkImpl : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (CharZeroMvPolynomialCondition.aevalIdentity_21 T.val gen q))
    rw [hmkImpl, ← CharZeroMvPolynomialCondition.aevalIdentity_21] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [hmkImpl]
    exact Subtype.ext ((CharZeroMvPolynomialCondition.aevalIdentity_21 T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.liftAlgHom (K := K) hinj, Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ hξ) ?_⟩
  convert complexInProof_11 using 1
  funext l
  exact (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory
