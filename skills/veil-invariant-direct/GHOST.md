# Auxiliary state (the ghost delivery)

When the run offers `submit_ghost_protocol`, you may add ordinary
fields to a copy of the model if recording history would make the proof simpler.
Preserve the original initialization and transitions on the original fields,
including how actions branch, make choices, and call procedures. Keep the
original theory, assumptions, and safety goals. Submit the candidate and
explain its initial values and update locations. If the judge accepts it,
work through the same proof loop on `layer=ghost` and its own clause file.
Finish with an accepted review and a passing full check on the approved model.
The checker refuses a candidate, before any review, that changes a safety
property, an assumption or other original theory declaration, an original
definition, an original action's parameters or an original field's type, or
that adds an assumption, a `trusted` clause, or an `instantiate` over an
original sort. New sorts (for a ghost tree, say), immutable symbols and `theory ghost`
definitions are allowed. Use sketches when they help.
