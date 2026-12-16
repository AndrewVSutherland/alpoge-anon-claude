import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.MvPolynomialAlgebraMap
import P.EllipticTranscendence.UnlikelyIntersections.UnfoldENNReal
import P.EllipticTranscendence.UnlikelyIntersections.Base2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ExpConditionCondition_2.hMulEqMulLeMulOfNonnegLeft

open Filter Topology JInvariantUnlikelyIntersections IsogenyEstimates
open UnlikelyIntersections.Z (hyp)
open DimFinrankCondition_2 (aevalLeMul mulEqDiagonal letIAlgS ringHomEqSupport evalIdentity_7)

noncomputable section

theorem rangeIdentity_34 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((aevalLeMul C x : ℕ) : ℕ∞) = UnlikelyIntersections.setTrdeg C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem rangeRangeIdentityLe {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : aevalLeMul C c ≤ aevalLeMul C P := by
  have h1 := UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((aevalLeMul C c : ℕ) : ℕ∞) ≤ (aevalLeMul C P : ℕ) := by
    rw [rangeIdentity_34, rangeIdentity_34, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem isAlgebraicInProof_5 {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem adjoinIffMvPolynomial {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem germIff {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : UnlikelyIntersections.Z.DualNumberInProof F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem germIff_2 {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : UnlikelyIntersections.Z.DualNumberInProof F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := germIff f fun _ => 0

theorem mvPolynomialEqGerm {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (UnlikelyIntersections.Z.DualNumberInProof F)]
    [Subsingleton (R →+* UnlikelyIntersections.Z.DualNumberInProof F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (mulEqDiagonal v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (mulEqDiagonal v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem subIffGermIffLe {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    aevalLeMul ℚ (mulEqDiagonal w) ≤ aevalLeMul ℚ (mulEqDiagonal v) :=
  DimFinrankCondition_2.subIff.unfoldENNReal.1 ℚ _ _ ι _ _ fun G hG => by
    rw [mvPolynomialEqGerm, germIff_2] at hG ⊢
    exact h G hG

theorem mvPolynomialAevalEq_3 {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    aevalLeMul ℚ (mulEqDiagonal w) = aevalLeMul ℚ (mulEqDiagonal v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (subIffGermIffLe v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (subIffGermIffLe w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem valueEqZero_1230 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : aevalLeMul C p = 0 := by
  simp [aevalLeMul, UnlikelyIntersections.setTrdeg, Set.range_eq_empty]

theorem addBound_499 {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : aevalLeMul C P + aevalLeMul ℚ c ≤ aevalLeMul ℚ P := by
  classical
  have h3 : DimFinrankCondition_2.finrankEqSubmodule (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold DimFinrankCondition_2.finrankEqSubmodule DimFinrankCondition_2.aevalEqZero
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := DimFinrankCondition_2.subIff.unfoldENNReal.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have h6Impl : aevalLeMul ℚ (Sum.elim P c) ≤ aevalLeMul ℚ P := rangeRangeIdentityLe _ _ (Sum.rec (fun i => isAlgebraicInProof_5 (adjoinIffMvPolynomial P i)) h1)
  have h7 : aevalLeMul C P ≤ aevalLeMul C (Sum.elim Empty.elim (Sum.elim P c)) := rangeRangeIdentityLe _ _
    fun i => isAlgebraicInProof_5 (adjoinIffMvPolynomial (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, valueEqZero_1230] at h4
  omega

variable {E : PeriodPairAlgIsAlgebraicLatticeData} {s : ℕ} {κ : Fin s → ℂ}

theorem inlIdentity_110 (ac : SubringCoreConditionCondition E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → dEqAdd E)
    {P : ι → submoduleInProof_26 E} (hP : ∀ i, SqrtAlgCondition F (P i)) : SqrtAlgCondition F (inlIdentity_2 a P) :=
  Finset.sum_induction _ (SqrtAlgCondition F) (fun u v hu hvImpl => ((ac.2.2.1 F hF u v 0).2.1 hu).2 hvImpl)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem toAlgHomIdentity_2 (σ : EvalEvalCondition κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem repIdentityEqToAlgHom (ac : SubringCoreConditionCondition E κ) (σ : EvalEvalCondition κ) {ι : Type} (P : ι → submoduleInProof_26 E) (i : ι ⊕ ι) :
    co (repIdentity_3 σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (toAlgHomIdentity_2 σ) (P i) 0 0).2.1, (ac.1 _ (toAlgHomIdentity_2 σ) (P i) 0 0).2.2.1]

theorem inlIdentityIdentity_15 {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → submoduleInProof_26 E) (i : ι) :
    inlIdentity_2 (Pi.single i 1) P = P i := by
  unfold inlIdentity_2
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem inlIdentityEqSubmodule {ι : Type} [Fintype ι] (a : ι → dEqAdd E) (z : ι → ℂ) :
    inlIdentity_2 a (fun i => (Submodule.Quotient.mk (z i) : submoduleInProof_26 E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (submoduleInProof_376 E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem hSLe {n : ℕ} {A B : Submodule (dEqAdd E) (Fin n → dEqAdd E)} (b2Impl : B2Impl E) (h : A ≤ B) : finrankIntermediateField A ≤ finrankIntermediateField B :=
  (b2Impl.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem baseInProof_20 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AlgebraicNumbersIsCMCondition E κ → SubmoduleAlgebraicNumbersCondition E → logHeightDistinct E κ := by
  rintro E s κ bs prodEqMul wz n P0 hb0Impl ⟨σ, η, hG, hO⟩
  have hb := (prodEqMul.1 n P0 hb0Impl).1 σ
  have t1 : subringIdentitySubmodule η ≤ subringIdentitySubmodule fun m => repIdentity_3 (σ m) (P0 m) := (subIffGermIffLe _ _ hG).trans (mvPolynomialAevalEq_3 (fun m => co (P0 m))
    (fun m => co (repIdentity_3 (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => repIdentityEqToAlgHom bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => repIdentity_3 (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, MvPolynomialAlgebraicNumbers_3 (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.b2Impl.1 (Fin n) (submoduleInProof_232 η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : subringIdentitySubmodule (fun m => submoduleInProof_475 b (η m)) = subringIdentitySubmodule fun m => submoduleInProof_475 b (P m) :=
    mvPolynomialAevalEq_3 _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have t3Impl : letIAlgS AlgebraicNumbersImpl (fun m => co (η m)) + subringIdentitySubmodule (fun m => submoduleInProof_475 b (η m)) ≤ subringIdentitySubmodule η := by
    let _ := DimFinrankCondition_2.algS AlgebraicNumbersImpl ℂ
    refine addBound_499 (C := UnlikelyIntersections.Z.DualNumberInProof AlgebraicNumbersImpl) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (mulEqDiagonal fun m => co (η m))))
        (UnlikelyIntersections.Z.DualNumberInProof ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, SqrtAlgCondition F (hat fun m => inlIdentity_2 (b l) (η m)) := fun l => by
        have h6Impl := inlIdentity_110 bs.act F (fun i => ⟨UnlikelyIntersections.Z.dualNumber_6 (κ i), mem_algebraicClosure_iff.2
          (((bs.zilberPinkHeightsIdentity.1 i).algHom UnlikelyIntersections.Z.dualNumber_6.toRatAlgHom).tower_top _), h3 _ (bs.zilberPinkHeightsIdentity.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (isAlgebraicInProof_5 (adjoinIffMvPolynomial _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (isAlgebraicInProof_5 (adjoinIffMvPolynomial _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [inlIdentity_2, ← map_smul, ← map_sum] at h6Impl
        rwa [show (fun m => inlIdentity_2 (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : AlgebraicNumbersImpl, algebraMap AlgebraicNumbersImpl ℂ u = co (submoduleInProof_475 b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (germIff _ _).mpr hu⟩
  have ltOfLeOfNeSubAddCancel : finrankIntermediateField (submoduleInProof_232 η) < n := (h2.and hO).exists.elim fun m hm => (hSLe bs.b2Impl hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, e3Impl⟩, e4⟩, e5⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b ltOfLeOfNeSubAddCancel hi)).exists
  have powBoundInProof_10 := (hSLe bs.b2Impl (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (submoduleRatFunc (P m)))).trans e3Impl.2.1
  omega

end

end ExpConditionCondition_2.hMulEqMulLeMulOfNonnegLeft
