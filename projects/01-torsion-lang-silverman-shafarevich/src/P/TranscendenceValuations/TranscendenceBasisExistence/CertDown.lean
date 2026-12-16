import P.TranscendenceValuations.TranscendenceBasisExistence.MemFieldRangeUp
import P.TranscendenceValuations.TranscendenceBasisExistence.HyperfilterDiv
import P.TranscendenceValuations.TranscendenceBasisValuations.IsTranscendenceBasisValuation

set_option autoImplicit false
noncomputable section
namespace UniformBounds.SubsetAdjoinRangeSubsetIffTheory
open Filter MvPolynomial Set IntermediateField GT

section
variable {k K L ν : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Finite ν] {ξ : ν → K}

theorem intermediateFieldInProof_27 (top : adjoin k (range ξ) = ⊤) : IntermediateFieldCharZeroCondition k K := ⟨(finite_range ξ).toFinset, by rw [Finite.coe_toFinset]; exact top⟩

theorem isAlgebraicAdjoin_5 {S : Set L} (h : adjoin k S = ⊤) : Algebra.IsAlgebraic (adjoin k S) L :=
  ⟨fun z => isAlgebraic_algebraMap (⟨z, h.ge trivial⟩ : adjoin k S)⟩

theorem topEqAlg [CharZero k] (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) {η : ν → L} (t : adjoin k (range ξ) = ⊤) (t' : adjoin k (range η) = ⊤)
    (h : ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ aeval η P = 0) (g : GeneralType k K) : GeneralType k L := by
  obtain ⟨j, rfl⟩ := hom t h
  exact sub k k L K j g (intermediateFieldInProof_27 t') (isAlgebraicAdjoin_5 (top_le_iff.1 (t'.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range _ _)))))

omit [Finite ν] in
theorem valuationLeCard (ξ : ν → K) (P : MvPolynomial ν k) :
    aeval (fun i => (⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range ξ))) P = 0 ↔ aeval ξ P = 0 :=
  (fMemTop_2 (adjoin k (range ξ)).val (fun i => ⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩) P).symm

theorem generalTypeIff [CharZero k] (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (t : adjoin k (range ξ) = ⊤) : GeneralType k (adjoin k (range ξ)) ↔ GeneralType k K :=
  ⟨topEqAlg sub (intermediateFieldEqTop_4 ξ) t (valuationLeCard ξ), topEqAlg sub t (intermediateFieldEqTop_4 ξ) fun P => (valuationLeCard ξ P).symm⟩

def Dt (S : Set (MvPolynomial ν k)) (g : Prop) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ν → L), adjoin k (range ξ) = ⊤ ∧ subgroupInProof_4 S ξ ∧ (GeneralType k L ↔ g)

variable {S : Set (MvPolynomial ν k)} {g g' : Prop}

omit [Finite ν] in
theorem subgroupInProof_4.vandermondeGtDet (h : subgroupInProof_4 S ξ) (e : GeneralType k (adjoin k (range ξ)) ↔ g) : Dt S g :=
  ⟨_, _, _, _, intermediateFieldEqTop_4 ξ, fun P => (valuationLeCard ξ P).trans (h P), e⟩

theorem Dt.toPIdentity [CharZero k] (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (a : Dt S g) (b : Dt S g') : g ↔ g' := by
  obtain ⟨K, _, _, ξ, t, p, e⟩ := a
  obtain ⟨L, _, _, η, t', p', e'⟩ := b
  exact e.symm.trans (Iff.trans ⟨topEqAlg sub t t' fun P => (p P).trans (p' P).symm, topEqAlg sub t' t fun P => (p' P).trans (p P).symm⟩ e')

variable [CharZero k] [IsAlgClosed k] (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (F : Type) [Field F] [Algebra k F] [IsAlgClosed F]
include sub down evalEqSum

theorem Dt.ext (a : Dt S g) : Dt (MvPolynomial.map (algebraMap k F) '' S) g := by
  obtain ⟨K, _, _, ξ, top, p, e⟩ := a
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K (intermediateFieldInProof_27 top) F
  have le : adjoin k (range ξ) ≤ ((adjoin F (range (j ∘ ξ))).restrictScalars k).comap j :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin F (range (j ∘ ξ)) ⟨i, rfl⟩)
  have t' : adjoin F (range (j ∘ ξ)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => le (top.ge trivial))))
  exact ⟨L, _, _, j ∘ ξ, t', p.ext j (evalEqSum.1 k F L K j (intermediateFieldInProof_27 top) aMemIntermediateField fr).2.1,
    Iff.trans ⟨down k F L K j (intermediateFieldInProof_27 top) fr, fun g => sub k F L K j g (intermediateFieldInProof_27 t') (isAlgebraicAdjoin_5 fr.1)⟩ e⟩

theorem Dt.finrankBound (a : Dt (MvPolynomial.map (algebraMap k F) '' S) g) : Dt S g := by
  obtain ⟨L, _, _, ξ, -, p, -⟩ := id a
  let := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq' rfl
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact p.finrankBound.vandermondeGtDet (((p.finrankBound.vandermondeGtDet Iff.rfl).ext sub down evalEqSum F).toPIdentity sub a)
end

section
variable {Q k k' ι ν : Type} [Field Q] [CharZero Q] [Field k] [Field k'] [Algebra Q k] [Algebra Q k'] [IsAlgClosed k] [IsAlgClosed k'] [Finite ν]
  {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition)
include sub down evalEqSum

theorem polynomialIdentity_2 (φ : k →ₐ[Q] k') (z : ι → k) : Dt (maxLeRange (φ ∘ z) '' T) g ↔ Dt (maxLeRange z '' T) g := by
  let := (φ : k →+* k').toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have e : maxLeRange (φ ∘ z) '' T = MvPolynomial.map (algebraMap k k') '' (maxLeRange z '' T) := by
    rw [image_image]
    exact image_congr fun A _ => (algebraMapEqCastRingHom φ z A).symm
  rw [e]
  exact ⟨Dt.finrankBound sub down evalEqSum k', Dt.ext sub down evalEqSum k'⟩

theorem fderivIdentity {c : ι → k} {c' : ι → k'} (h : ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0) (a : Dt (maxLeRange c '' T) g) :
    Dt (maxLeRange c' '' T) g := by
  obtain ⟨M, _, _, _, z, φ, φ', rfl, rfl⟩ := finrankEqWithTop h
  exact (polynomialIdentity_2 sub down evalEqSum φ' z).2 ((polynomialIdentity_2 sub down evalEqSum φ z).1 a)
end

theorem low (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (model : UniformBounds.GeneralTypeCardCondition) (cert : UniformBounds.GeneralTypeCardCondition_2) {k F G E σ κ : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : subfieldInProof_3 π) (hPowLeG : subfieldInProof_3 ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Finite σ] [Fintype κ]
    {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (top : ∀ n, adjoin k (range (ξ n)) = ⊤) {e : κ → σ}
    (b : IsTranscendenceBasis F (y ∘ e)) (tb : ∀ᶠ n in hyperfilter ℕ, IsTranscendenceBasis k (ξ n ∘ e)) (g : GeneralType F E) :
    ∃ n, GeneralType k (B n) := by
  classical
  obtain ⟨D, hD, -⟩ := (vEqZero F E g.1 κ _ b).1
  obtain ⟨M, x, θ, m, N, minpolyIdentity⟩ := model F E g.1 κ _ D hD g
  have this (n) : ∃ D' : κ → Derivation k (B n) (B n), IsTranscendenceBasis k (ξ n ∘ e) → subringInProof_4 (ξ n ∘ e) D' := by
    by_cases c : IsTranscendenceBasis k (ξ n ∘ e)
    · exact (vEqZero k (B n) (intermediateFieldInProof_27 (top n)) κ _ c).1.exists.imp fun _ p _ => p
    · exact ⟨0, fun p => (c p).elim⟩
  choose D' hD' using this
  have r (a) (u : E) (f) (p : ϖ f = ρ u) : ρ (D a u) = ϖ fun n => D' n a (f n) := by
    let := ρ.toAlgebra
    let := (ρ.comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E G := .of_algebraMap_eq' rfl
    choose Δ hΔ using fun a => existsDerivation_9 l hPowLeG ρ h (fun _ => rfl) fun n => D' n a
    refine (IsEquivIffValLeOneFgAdjoinOfFiniteTheory.finrankBound b hD.dual (D' := Δ) (fun a c => (congrArg (Δ a) (hy (e c))).trans ((hΔ a _).trans
      (((hPowLeG.eq _ (if a = c then 1 else 0)).2 (tb.mono fun n q => ((hD' n q).dual a c).trans ?_)).trans ?_))) a u).symm.trans
        ((congrArg (Δ a) p.symm).trans (hΔ a f))
    · split_ifs <;> rfl
    · split_ifs <;> simp
  choose x' hx using fun i => hPowLeG.gEqInl (ρ (x i))
  obtain ⟨θ', hθ⟩ := hPowLeG.gEqInl (ρ θ)
  have mvPolynomialBound_2 : subringInProof_5 ϖ ρ (aevalIdentity_2 F x) fun n => aevalIdentity_2 k fun i => x' i n :=
    ⟨_, inferInstance, x, fun n i => x' i n, rfl, fun _ => rfl, fun i => (hx i).symm⟩
  have equivPerm : subringInProof_5 ϖ ρ (submoduleInProof_53 F (fun a => D a) x) fun n => submoduleInProof_53 k (fun a => D' n a) fun i => x' i n :=
    ⟨Option κ → Fin M, inferInstance, fun J => pderivDivisibility (fun a => D a) (x ∘ J), fun n J => pderivDivisibility (fun a => D' n a) ((fun i => x' i n) ∘ J), rfl,
      fun _ => rfl, fun J => detIdentity_55 ρ fun a c => by
        cases a with
        | none => exact (hx _).symm
        | some a => exact r a _ _ (hx _)⟩
  have c1 := hyperfilterInProof l hPowLeG ρ h ((subringInProof_5.ackMembership hθ.symm).mul (mvPolynomialBound_2.pow _)) ((equivPerm.pow _).mul (mvPolynomialBound_2.pow _)) minpolyIdentity.cert
  have mem (a) (f) (p : a ∈ insert 1 (range (y ∘ e))) (q : ρ a = ϖ f) : ∀ᶠ n in hyperfilter ℕ, f n ∈ range fun i => x' i n := by
    obtain ⟨i, rfl⟩ := minpolyIdentity.mem p
    exact ((hPowLeG.eq _ _).1 ((hx i).trans q)).mono fun n z => ⟨i, z⟩
  have c2 := mem 1 1 (.inl rfl) ((map_one ρ).trans (map_one ϖ).symm)
  have c3Impl := eventually_all.2 fun a => mem _ _ (.inr ⟨a, rfl⟩) (hy (e a))
  have ofNatCond := eventually_all.2 fun i => adjoinMembership_14 l hPowLeG ρ h (ξ := fun n i => x' i n) (fun i => (hx i).symm) (minpolyIdentity.top.ge trivial) (hy i)
  have ofNatCond_2 := Ultrafilter.eventually_not.2 fun z => minpolyIdentity.ne ((map_eq_zero ρ).1 (hθ.symm.trans ((hPowLeG.ker θ').2 z)))
  obtain ⟨n, ⟨p0, p1, p2⟩, p3Impl, primrecGtPair, primrecGt⟩ := ((tb.and (c1.and c2)).and (c3Impl.and (ofNatCond.and ofNatCond_2))).exists
  exact ⟨n, (cert k (B n) (intermediateFieldInProof_27 (top n)) κ _ (D' n) (hD' n p0) M (fun i => x' i n) (θ' n) m N ⟨insert_subset p2 (range_subset_iff.2 p3Impl),
    top_le_iff.1 ((top n).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 primrecGtPair))), primrecGt, minpolyIdentity.pos, p1⟩).1⟩

theorem mvPolynomialIffHyperfilter (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (model : UniformBounds.GeneralTypeCardCondition) (cert : UniformBounds.GeneralTypeCardCondition_2) (evalEqZero_3 : UniformBounds.ElimAlgebraMapCondition) {Q k ι ν : Type} [Field Q] [CharZero Q] [Field k]
    [Algebra Q k] [IsAlgClosed k] [Finite ι] [Fintype ν] {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} {c : ℕ → ι → k}
    (a : ∀ n, Dt (maxLeRange (c n) '' T) g) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra Q F) (z : ι → F),
      (∀ P : MvPolynomial ι Q, aeval z P = 0 ↔ ∀ᶠ n in hyperfilter ℕ, aeval (c n) P = 0) ∧ Dt (maxLeRange z '' T) g := by
  choose B specInProof_3 botGt ξ top gp e using a
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, hPowLeG, h, hk, hy, t⟩ := subfieldEqTop k ξ
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨_, hq⟩ : ∃ _ : Algebra Q F, ∀ r, algebraMap Q F r = π fun _ => algebraMap Q k r :=
    ⟨((algebraMap k F).comp (algebraMap Q k)).toAlgebra, fun r => hk _⟩
  obtain ⟨p, pt⟩ := aevalEqZero_72 l hPowLeG ρ h hq hy gp
  obtain ⟨κ, _, u, -, b⟩ := existsInjectiveIsTranscendenceBasis t
  exact ⟨F, _, l.nontrivialTensorProduct, _, fun i => π fun n => c n i, l.starIffHyperfilter (RingHom.id F) (γ := algebraMap Q F) (g := fun _ => algebraMap Q k) hq
    (z := c) (y := fun i => π fun n => c n i) fun _ => rfl, E, _, _, y, t, p,
    fun q => (low vEqZero model cert l hPowLeG ρ h hy top b (hyperfilterIsTranscendenceBasis l hPowLeG ρ h hy top pt b) q).elim fun n => (e n).1,
    fun q => (generalTypeIff sub t).1 (generalTypeAdjoin_2 sub evalEqZero_3 l hPowLeG ρ h hk hy pt id (fun _ => rfl) fun n => (generalTypeIff sub (top n)).2 ((e n).2 q))⟩

theorem logGtRec : UniformBounds.GeneralPositionUniformBounds := by
  intro vEqZero sub down evalEqSum model cert evalEqZero_3 _ ι ν _ _ T p hp
  by_contra H
  obtain ⟨s, s0, hs⟩ := rNeAlgebraMap p hp
  obtain ⟨M, _, _, _, hM⟩ := aevalIdentity ℚ ι
  have key (g : Prop) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℚ F) (z : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval z P = 0 ↔ P ∈ p) ∧ Dt (maxLeRange z '' T) ¬ g := by
    have this (n) : ∃ c : ι → M, (∀ P ∈ p, aeval c P = 0) ∧ aeval c (s n) ≠ 0 ∧ Dt (maxLeRange c '' T) ¬ g := by
      by_contra z
      refine H ⟨s n, s0 n, g, fun k _ _ _ c c1 c2 L _ _ ξ hξ => by_contra fun w => ?_⟩
      obtain ⟨c', e⟩ := hM k c
      refine z ⟨c', fun P m => (e P).1 (c1 P m), mt (e _).2 c2, fderivIdentity sub down evalEqSum e (subgroupInProof_4.vandermondeGtDet (ξ := ξ) (fun P => (hξ P).trans ?_)
        (iff_not_comm.1 (not_iff.1 w).symm))⟩
      simp only [forall_mem_image, aevalIdentity_227]
      exact forall_congr' fun x => ⟨fun a b => a fun A m => b m, fun a b => a fun A m => b A m⟩
    choose c c1 c2 c3Impl using this
    obtain ⟨F, _, _, _, z, z1Impl, z2Impl⟩ := mvPolynomialIffHyperfilter vEqZero sub model cert evalEqZero_3 c3Impl
    refine ⟨F, inferInstance, inferInstance, inferInstance, z, fun P => (z1Impl P).trans ⟨fun a => by_contra fun w => ?_, fun m => .of_forall fun n => c1 n P m⟩, z2Impl⟩
    obtain ⟨m, hm⟩ := hs P w
    obtain ⟨n, q, r⟩ := (a.and (mLeN_3 m)).exists
    obtain ⟨R, e⟩ := hm n r
    exact c2 n (by rw [e, map_mul, q, zero_mul])
  obtain ⟨F, _, _, _, z, z1Impl, z2Impl⟩ := key True
  obtain ⟨F', _, _, _, z', w1Impl, w2Impl⟩ := key False
  have := charZero_of_injective_algebraMap (algebraMap ℚ F').injective
  exact ((fderivIdentity sub down evalEqSum (fun P => (z1Impl P).trans (w1Impl P).symm) z2Impl).toPIdentity sub w2Impl).2 not_false trivial

end UniformBounds.SubsetAdjoinRangeSubsetIffTheory
