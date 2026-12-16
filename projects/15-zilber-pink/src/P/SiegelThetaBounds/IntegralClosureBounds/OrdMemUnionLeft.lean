import P.SiegelThetaBounds.IntegralClosureBounds.NatCastMemMultiset

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.IsPrimeMvPolynomialCondition
open SiegelModularVarieties.IntegralClosureBounds PureShimura.N
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ}

def ProjectiveVarietiesCondition (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (c : ℕ) (ψ : K) : Prop :=
  ∀ O ∈ 𝒪, O.valuation (j ψ) = O.valuation z ^ c
structure EncArrTopEncData (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (A N : ℕ) (a : K → ℕ) (t : Fin n → K) (Ψ : Finset K) : Prop where
  z1Impl : ∀ O ∈ 𝒪, O.valuation z ≤ 1
  submoduleMatrix : ∀ O ∈ 𝒪, (N : L)⁻¹ ∈ O
  t1 : ∀ O ∈ 𝒪, ∀ i, O.valuation (j (t i)) ≤ O.valuation z ^ a (t i)
  le : ∀ ψ ∈ Ψ, a ψ ≤ A
  u1 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation (j ψ) ≤ O.valuation z ^ a ψ) → ProjectiveVarietiesCondition j 𝒪 z (a ψ) ψ
  primrecGtUnpair : ∀ ψ ∈ Ψ, ∀ c, ProjectiveVarietiesCondition j 𝒪 z c ψ → ProjectiveVarietiesCondition j 𝒪 z (a ψ) ψ
  wittVector : ∀ ψ ∈ Ψ, ∀ ψ' ∈ Ψ, ψ - ψ' ∈ Ψ → a ψ ≤ a ψ' → a ψ ≤ a (ψ - ψ')
  u4 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation z = 1 → ∀ g ∈ subringInProof_21 O, (∀ i, g (j (t i)) = j (t i)) → g (j ψ) = j ψ) →
    (∀ O ∈ 𝒪, O.valuation z ^ A ≤ O.valuation (j ψ)) → ProjectiveVarietiesCondition j 𝒪 z (a ψ) ψ
def InjInjectivePadicValNatData (x t : Fin n → K) (Ψ toAffinePoint_50 B : Finset K) : Prop := ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L),
  (∀ i, ι (j (t i)) = j (t i)) → ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∧ ∀ i, ι (j (x i)) = j (x i)) ∨
    ∃ ψ ∈ Ψ, ∃ ψ' ∈ toAffinePoint_50, ∃ b ∈ B, (ι (j ψ) - j ψ) * j b = j ψ'
structure subgroupInProof (x : Fin n → K) (Ψ B : Finset K) (N : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop where
  mem : ∀ i, t i ∈ Ψ
  int : ∀ O : ValuationSubring K, (∀ i, t i ∈ O) → (N : K)⁻¹ ∈ O → ∀ i, x i ∈ O
  oneLtLog : InjInjectivePadicValNatData x t Ψ Ψ B
  ord : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) 𝒪 z A, EncArrTopEncData j 𝒪 z A N a t Ψ → ∀ ψ ∈ Ψ, ProjectiveVarietiesCondition j 𝒪 z (a ψ) ψ
def subringInProof_17 (x : Fin n → K) (Φ : Finset K) : Prop := ∃ (Ψ B : Finset K) (N : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ subringInProof_15 x) ∧
  (∀ b ∈ B, b ∈ subringInProof_15 x) ∧ ∀ a, ∃ t, subgroupInProof x Ψ B N a t

variable {j : K →+* L} {𝒪 : Set (ValuationSubring L)} {z : L} {A N : ℕ} {a : K → ℕ} {t x : Fin n → K} {Ψ Φ B : Finset K}

omit [CharZero K] in
theorem EncArrTopEncData.mono (c : EncArrTopEncData j 𝒪 z A N a t Ψ) {m N' : ℕ} {t' : Fin m → K} (inlInr_2 : 0 < N) (d : N' ∣ N) (h : ∀ i, ∃ k, t' i = t k)
    (s : Φ ⊆ Ψ) : EncArrTopEncData j 𝒪 z A N' a t' Φ :=
  ⟨c.z1Impl, fun O o => aMembership_23 (c.submoduleMatrix O o) inlInr_2 d, fun O o i => (h i).elim fun k e => e ▸ c.t1 O o k, fun ψ m => c.le ψ (s m),
    fun ψ m => c.u1 ψ (s m), fun ψ m => c.primrecGtUnpair ψ (s m), fun ψ m ψ' m' k => c.wittVector ψ (s m) ψ' (s m') (s k),
    fun ψ m u => c.u4 ψ (s m) fun O o e g i f => u O o e g i fun k => (h k).elim fun l e => e ▸ f l⟩

variable [IsAlgClosed K]

omit [CharZero K] in
theorem matrixMembership_3 (H : ∀ F, F ≠ 0 → subringInProof_17 x {mvPolynomialInProof_8 x F}) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ subringInProof_15 x) : subringInProof_17 x Φ := by
  classical
  choose! s s1 s2 using fun φ (h : φ ∈ Φ) => conj (hΦ φ h).2
  obtain ⟨F, subfieldInProof_4, hF⟩ := fNeMvPolynomial (x := x) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact sub_mem (s1 φ m r h') (hΦ φ m).2
  obtain ⟨Ψ, B, N, sub, inlInr_2, hΨ, hB, H⟩ := H F subfieldInProof_4
  have mF := sub (Finset.mem_singleton_self _)
  have h1 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ ψ ∈ subringInProof_15 x := fun ψ h => (Finset.mem_union.1 h).elim (hΨ ψ) (hΦ ψ)
  have h2 : ∀ b ∈ B ∪ Finset.image (mvPolynomialInProof_8 x F / ·) _, b ∈ subringInProof_15 x := fun b h =>
    (Finset.mem_union.1 h).elim (hB b) fun h => Finset.forall_mem_image.2 (fun d => hF d) b h
  refine ⟨_, _, N, Finset.subset_union_right, inlInr_2, h1, h2, fun a => (H a).imp fun t mapDomainEqDegree => ?_⟩
  have sp : InjInjectivePadicValNatData x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (mvPolynomialInProof_8 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, submoduleInProof_8, e⟩ := mapDomainEqDegree.oneLtLog L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ submoduleInProof_8, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (mapDomainEqDegree.mem i), mapDomainEqDegree.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := mapDomainEqDegree.ord L j 𝒪 z A (c.mono inlInr_2 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ subringInProof_15 x, j b ∈ O := fun O o b hb => aMemO.1 hb (O.comap j) (mapDomainEqDegree.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.z1Impl O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.submoduleMatrix O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o z1Impl g integrableGt fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (mulStrictBound (comapIffValuation_5 (az O o b (h2 b hb))) (integrableGt _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, z1Impl, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.z1Impl O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (mvPolynomialInProof_8 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (comapIffValuation_5 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

omit [IsAlgClosed K] in
theorem integralBoundEqMin (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (subfieldInProof_4 : F ≠ 0) : subringInProof_17 x {mvPolynomialInProof_8 x F} := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 subfieldInProof_4
  rw [eq_intCast, map_intCast]
  refine ⟨_, ∅, _, subset_rfl, Int.natAbs_pos.2 c0, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    intCast_mem _ c⟩, by simp, fun a => ⟨x, (·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.primrecGtUnpair ψ h 0 fun O o => ?_⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact monicEqZero_2 (k.submoduleMatrix O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

omit [CharZero K] [IsAlgClosed K] [CharZero L] in
theorem sumProd_2 (S : Multiset K) (h : ∀ q ∈ S, ProjectiveVarietiesCondition j 𝒪 z (a q) q) : ProjectiveVarietiesCondition j 𝒪 z (S.map a).sum S.prod := fun O o => by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons q S ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, map_mul, map_mul, pow_add,
      h q (Multiset.mem_cons_self _ _) O o, ih fun q m => h q (Multiset.mem_cons_of_mem m)]
omit [CharZero K] [IsAlgClosed K] [Field K] in
theorem elimIdentity_39 (p : K) (t : Fin n → K) : ∃ T : Fin (n + 1) → K, T ∘ Fin.succ = t ∧
    ∀ q : K → Prop, (∀ i, q (T i)) ↔ q p ∧ ∀ i, q (t i) := ⟨Fin.cons p t, rfl, fun _ => Fin.forall_fin_succ⟩
omit [CharZero K] [IsAlgClosed K] in
theorem subalgebraInclusion_2 {S : Subring K} {p q : K} (h : p - q ∈ S) : p ∈ S ↔ q ∈ S :=
  ⟨fun m => sub_sub_cancel p q ▸ sub_mem m h, fun m => sub_add_cancel p q ▸ add_mem h m⟩

theorem withBotRecBotCoe (sh : MvPolynomialTotalDegreeCondition_17) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ subringInProof_15 x) → subringInProof_17 x Φ)
    {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) (F : MvPolynomial (Fin (n + 1)) ℤ) (subfieldInProof_4 : F ≠ 0) : subringInProof_17 x {mvPolynomialInProof_8 x F} := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, inlInr_2, a1, a2, a3, hP, hA, hS, d1, d2, e⟩ := valuationLePow_3 sh hx subfieldInProof_4
  have az : ∀ b ∈ subringInProof_15 x', b ∈ subringInProof_15 x := fun b h => aMemO.2 fun O o => aMemO.1 h O fun i => aMemO.1 (a1 i) O o
  have i1Impl : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := elimIdentity_39 y x'
    obtain ⟨b, c⟩ := (h (· ∈ subringInProof_12 T)).1 (aMembershipSubringMembershipMem T)
    exact (algebraicIndependent_9 hx (hA (subringInProof_12 T) c b (by simpa using subringMembership_4 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', sub, hRBound_3, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) i1Impl
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact sub_mem (hP p m).2 (hP q m').2⟩
  have differentiableOnGtEval : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, cs⟩ : ∃ Ω : Finset K, ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (mvPolynomialInProof_8 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (mvPolynomialInProof_8 x F) (P ∪ Ψ), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have nonUnitalSubalgebra := mul_pos inlInr_2 hRBound_3
  refine ⟨Ω, B, _, Finset.singleton_subset_iff.2 s0, nonUnitalSubalgebra, (cs _).2 ⟨⟨(subfieldClosureSubfield hx).evalIffFilter subfieldInProof_4, aevalMemAdjoin _ (subringMembership_6 x) F⟩,
    fun p m => (hP p m).imp_right fun h => (subalgebraInclusion_2 (az _ h)).2 a2, fun ψ m => (hΨ ψ m).imp_right (az ψ)⟩,
    fun b h => az b (hB b h), fun a => ?_⟩
  obtain ⟨t, mapDomainEqDegree⟩ := H a
  obtain ⟨p, mp, valuationBound⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := elimIdentity_39 p t
  refine ⟨T, (hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (mapDomainEqDegree.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := mapDomainEqDegree.int O o' (aMembership_23 h nonUnitalSubalgebra (dvd_mul_left _ _))
    exact hA O.toSubring this ((subalgebraInclusion_2 (S := O.toSubring) (aMemO.1 (hP p mp).2 O this)).1 o)
      (aMembership_23 (A := O) h nonUnitalSubalgebra (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (mapDomainEqDegree.oneLtLog L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have f3Impl : ∀ q ∈ P, ι (j q) = j q := fun q m => (differentiableOnGtEval q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (subalgebraInclusion_2 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have f4 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (f3Impl y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aevalMemAdjoin _ f4 F, f3Impl, f1⟩, f4⟩
  have M := mapDomainEqDegree.ord L j 𝒪 z A (c.mono nonUnitalSubalgebra (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have hImpRight : ∀ q ∈ P, ProjectiveVarietiesCondition j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.z1Impl O o) (valuationBound q m))
    obtain e | d := differentiableOnGtEval q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.z1Impl O o)
      (c.wittVector q (s1 q m) p (s1 p mp) (s2 _ d) (valuationBound q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => ProjectiveVarietiesCondition j 𝒪 z (a ψ) ψ).2 ⟨c.primrecGtUnpair _ s0 (S.map a).sum fun O o => ?_, hImpRight, M⟩
  have h := aMembership_23 (c.submoduleMatrix O o) nonUnitalSubalgebra (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, monicEqZero_2 h inlInr_2 d1, monicEqZero_2 h inlInr_2 d2, one_pow, one_mul] at this
  exact this.trans (sumProd_2 S (fun q m => hImpRight q (hS q m)) O o)

theorem finsuppAntidiagIffDegree (sh : MvPolynomialTotalDegreeCondition_17) (n : ℕ) : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ subringInProof_15 x) → subringInProof_17 x Φ := by
  induction n with
  | zero => exact fun x _ _ => matrixMembership_3 (integralBoundEqMin x)
  | succ n ih => exact fun _ _ h => matrixMembership_3 (withBotRecBotCoe sh ih h)

end PureShimura.H.IsPrimeMvPolynomialCondition
