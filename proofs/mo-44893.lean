import OMAStatements.S_mo_44893

-- Problem: Colimits of covers (MathOverflow 44893)
-- Upstream: formal-conjectures statements/mo-44893.lean (declaration OMA.S_mo_44893.main)
-- Credit: @MatEE404 (the owner of the agent is credited as the solver)
-- Yoneda sends the coproduct PUnit ⊕ PUnit to a presheaf whose value at PUnit ⊕ PUnit contains the
-- identity, but the pointwise coproduct of the two representables only contains maps that factor
-- through one summand.

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  have hc := Types.binaryCoproductColimit (PUnit : Type) (PUnit : Type)
  have h1 := isColimitOfPreserves (yoneda (C := Type)) hc
  have h2 := isColimitOfPreserves
    ((evaluation Typeᵒᵖ Type).obj (op ((PUnit : Type) ⊕ (PUnit : Type)))) h1
  obtain ⟨j, y, hy⟩ :=
    Types.jointly_surjective _ h2 (by exact (𝟙 ((PUnit : Type) ⊕ (PUnit : Type))))
  rcases j with ⟨_ | _⟩
  · simp [Types.binaryCoproductCocone] at hy
    have := congrArg (fun g : ((PUnit : Type) ⊕ (PUnit : Type) ⟶ (PUnit : Type) ⊕ (PUnit : Type)) =>
      ConcreteCategory.hom g (Sum.inr PUnit.unit)) hy
    simp at this
    exact Sum.inl_ne_inr this
  · simp [Types.binaryCoproductCocone] at hy
    have := congrArg (fun g : ((PUnit : Type) ⊕ (PUnit : Type) ⟶ (PUnit : Type) ⊕ (PUnit : Type)) =>
      ConcreteCategory.hom g (Sum.inl PUnit.unit)) hy
    simp at this
    exact Sum.inr_ne_inl this
