import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace letIAlgebraMapMap

open MvPolynomial

theorem evalEqCoeff_6 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X y : Ω)
    (H : MvPolynomial (Fin 2) K) :
    Polynomial.eval y (Polynomial.map (aeval fun _ : Fin 1 => X).toRingHom
      (finSuccEquiv K 1 H)) = aeval (Fin.cons y (fun _ => X) : Fin 2 → Ω) H := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

theorem heightOneSpectrumEqAsIdeal_2 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X : Ω)
    (hX : Transcendental K X) (H : MvPolynomial (Fin 2) K) (hH : H ≠ 0) :
    {y : Ω | aeval (Fin.cons y (fun _ => X) : Fin 2 → Ω) H = 0}.Finite := by
  have hc : Function.Injective (aeval fun _ : Fin 1 => X : MvPolynomial (Fin 1) K →ₐ[K] Ω) :=
    algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_unique_type_iff.mpr hX)
  have hP : Polynomial.map (aeval fun _ : Fin 1 => X).toRingHom (finSuccEquiv K 1 H) ≠ 0 := by
    intro h
    apply hH
    have h1 : finSuccEquiv K 1 H = 0 :=
      Polynomial.map_injective _ hc (h.trans (Polynomial.map_zero _).symm)
    exact (finSuccEquiv K 1).injective (h1.trans (map_zero _).symm)
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun y hy => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, evalEqCoeff_6] at hy ⊢
  exact hy

theorem aevalIdentity_863 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X : Ω)
    (hX : Transcendental K X) (H : MvPolynomial (Fin 2) K) (hH : H ≠ 0) :
    {w : Fin 2 → Ω | w 1 = X ∧ aeval w H = 0}.Finite := by
  refine ((heightOneSpectrumEqAsIdeal_2 X hX H hH).image fun y => (Fin.cons y (fun _ => X) : Fin 2 → Ω)).subset
    fun w hw => ⟨w 0, ?_, ?_⟩
  · have e : (Fin.cons (w 0) (fun _ => X) : Fin 2 → Ω) = w := by
      funext m
      fin_cases m
      · rfl
      · exact hw.1.symm
    simp only [Set.mem_ofPred_eq, e]
    exact hw.2
  · funext m
    fin_cases m
    · rfl
    · exact hw.1.symm

theorem aevalIdentity_119 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X : Ω)
    (hX : Transcendental K X) (H : MvPolynomial (Fin 2) K) (hH : H ≠ 0) (j : Fin 2) :
    {w : Fin 2 → Ω | w j = X ∧ aeval w H = 0}.Finite := by
  fin_cases j
  · have hHImpl : rename (Equiv.swap (0 : Fin 2) 1) H ≠ 0 := fun h =>
      hH (rename_injective _ (Equiv.injective _) (h.trans (map_zero _).symm))
    refine ((aevalIdentity_863 X hX _ hHImpl).image fun v => v ∘ Equiv.swap (0 : Fin 2) 1).subset
      fun w hw => ⟨w ∘ Equiv.swap (0 : Fin 2) 1, ⟨?_, ?_⟩, ?_⟩
    · simpa using hw.1
    · rw [aeval_rename]
      have e : (w ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1 = w := by
        funext m
        simp
      rw [e]
      exact hw.2
    · funext m
      simp
  · exact aevalIdentity_863 X hX H hH

theorem sMembership_27 {E L Ω : Type} [Field E] [Field L] [Algebra E L] [Field Ω] (ψ : L →+* Ω)
    (S : Subfield Ω) (s : Set L) (hs : IntermediateField.adjoin E s = ⊤)
    (hE : ∀ e, ψ (algebraMap E L e) ∈ S) (hsS : ∀ x ∈ s, ψ x ∈ S) (x : L) : ψ x ∈ S := by
  let T : IntermediateField E L := (S.comap ψ).toIntermediateField hE
  have h : IntermediateField.adjoin E s ≤ T := IntermediateField.adjoin_le_iff.mpr hsS
  rw [hs] at h
  exact h IntermediateField.mem_top

end letIAlgebraMapMap

theorem letIAlgebraMapMap : FilterConditionFreeRingCondition := by
  intro _ hdInProof naturalInProof_50 supportRenameOfInjective A B E L _ _ _ _ _ _ _ g a t ρ n z G k dualNumber_36 hT eqnCutSubIff leMaxRight hP hk
  by_contra hna
  obtain ⟨σ, hσ, hPowEqPowSucc⟩ := naturalInProof_50 E k (t a) hna
  obtain ⟨j, hj⟩ := (hdInProof E L n z G).1 hP hT
  have hfd := (((hdInProof E L n z G).2 j hj).2 hP).1
  let K := AlgebraicClosure E
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  let Ω := AlgebraicClosure (RatFunc K)
  let X : Ω := algebraMap (RatFunc K) Ω RatFunc.X
  have hX : Transcendental K X :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) Ω).injective).mpr
      RatFunc.transcendental_X
  choose ψ hCoeffEqU hContDiffAtIdentity_2 using fun i => supportRenameOfInjective E L K Ω (σ i) (z j) X hj hfd hX
  have hψ : ∀ i e, ψ i (algebraMap E L e) = algebraMap K Ω (σ i e) := fun i e => by
    simpa using congrArg (· e) (hCoeffEqU i)
  let H : MvPolynomial (Fin 2) K := MvPolynomial.map (algebraMap E K) G
  have hH : H ≠ 0 := fun h => hP.2.1
    (MvPolynomial.map_injective _ (algebraMap E K).injective (h.trans (map_zero _).symm))
  let S : Set (Fin 2 → Ω) := {w | w j = X ∧ MvPolynomial.aeval w H = 0}
  have hpts : ∀ i, (fun m => ψ i (z m)) ∈ S := by
    intro i
    refine ⟨hContDiffAtIdentity_2 i, ?_⟩
    have e1 : ψ i (MvPolynomial.aeval z G) =
        MvPolynomial.eval₂ ((ψ i).comp (algebraMap E L)) (fun m => ψ i (z m)) G := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
      rfl
    rw [hP.2.2.1, map_zero, hCoeffEqU i] at e1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e1, MvPolynomial.eval₂_eq,
      MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [RingHom.comp_apply, hPowEqPowSucc i _ (hk d)]
    rfl
  have hfin : S.Finite := letIAlgebraMapMap.aevalIdentity_119 X hX H hH j
  have := hfin.to_subtype
  obtain ⟨w₀, hw₀⟩ := Finite.exists_infinite_fiber fun i : ℕ => (⟨_, hpts i⟩ : S)
  let I : Set ℕ := (fun i : ℕ => (⟨_, hpts i⟩ : S)) ⁻¹' {w₀}
  have hI : I.Infinite := Set.infinite_coe_iff.mp hw₀
  have hIEqIdeal : ∀ i ∈ I, ∀ m, ψ i (z m) = w₀.1 m := fun i hi m =>
    congrFun (congrArg Subtype.val (Set.mem_singleton_iff.mp hi)) m
  let L' : IntermediateField K Ω := IntermediateField.adjoin K (Set.range w₀.1)
  have hmem : ∀ i ∈ I, ∀ x : L, ψ i x ∈ L' := fun i hi x =>
    letIAlgebraMapMap.sMembership_27 (E := E) (ψ i) L'.toSubfield (Set.range z) hP.1
      (fun e => by rw [hψ]; exact L'.algebraMap_mem _)
      (by
        rintro _ ⟨m, rfl⟩
        rw [hIEqIdeal i hi m]
        exact IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) x
  have hAevalEqMvPolynomial_2 : X ∈ L' := w₀.2.1 ▸ IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.Transcendental K L' :=
    ⟨⟨⟨X, hAevalEqMvPolynomial_2⟩, (transcendental_algebraMap_iff (R := K) (A := Ω) (S := L')
      Subtype.val_injective).mp hX⟩⟩
  have hgen : ∀ i ∈ I, ∃ ρ' : B →+* L', GeneratesInProof ((σ i).comp t) ρ' := by
    intro i hi
    let ρ' : B →+* L' := ((ψ i).comp ρ).codRestrict L' fun b => hmem i hi (ρ b)
    refine ⟨ρ', ?_, ?_⟩
    · refine RingHom.ext fun x => Subtype.ext ?_
      have h1 := congrArg (· x) leMaxRight.1
      simp only [RingHom.comp_apply] at h1
      change ψ i (ρ (algebraMap A B x)) = algebraMap K Ω (σ i (t x))
      rw [h1, hψ]
    · let M := IntermediateField.adjoin K (Set.range ρ')
      have hM : ∀ x : L, ψ i x ∈ M.map L'.val := fun x =>
        letIAlgebraMapMap.sMembership_27 (E := E) (ψ i) (M.map L'.val).toSubfield (Set.range ρ) leMaxRight.2
          (fun e => by rw [hψ]; exact (M.map L'.val).algebraMap_mem _)
          (by
            rintro _ ⟨b, rfl⟩
            change _ ∈ M.map L'.val
            rw [IntermediateField.mem_map]
            exact ⟨ρ' b, IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩, rfl⟩) x
      have hL : L' ≤ M.map L'.val := IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨m, rfl⟩
        rw [← hIEqIdeal i hi m]
        exact hM _)
      refine eq_top_iff.mpr fun y _ => ?_
      have hy := hL y.2
      rw [IntermediateField.mem_map] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      have : x = y := Subtype.ext hxy
      exact this ▸ hx
  have hsub : (fun i => (σ i).comp t) '' I ⊆
      {t' : A →+* K | t' g ≠ 0 ∧ ∃ ρ' : B →+* L', GeneratesInProof t' ρ'} := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(map_ne_zero (σ i)).mpr eqnCutSubIff, hgen i hi⟩
  refine (hI.image fun i _ i' _ h => hσ ?_) ((dualNumber_36 K L' ‹_›).subset hsub)
  simpa using congrArg (· a) h

end Arithmetic.SmoothCurve.NodalFamilyLemmas
