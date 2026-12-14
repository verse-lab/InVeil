-- The txn and key domains are the same as in instance.toml and tlc.cfg.
set_option veil.violationIsError false in
#model_check { CahillExecution.configuredSorts with } { CahillExecution.configuredTheory with }
