"""Checker tool permissions for the inference and TLAPS stages."""

_READ = ('workspace', 'runs', 'inspect_run', 'evidence_summary', 'read_artifact', 'save_note',
         'raise_model_concern', 'report_tool_problem', 'certify_trace', 'run_model')
_CHECK = ('check', 'continue_check', 'cancel_check', 'inspect_check')
_PROOF = ('export_goal', 'try_proof', 'beam_probe', 'add_lemma', 'replace_lemma',
          'check_premises', 'smt_results', 'certificate', 'open_goals')
_REVIEW = ('workspace', 'runs', 'inspect_run', 'evidence_summary', 'read_artifact',
           'certify_trace', 'run_model')
_CHAIN = ('chain_status', 'chain_step', 'submit_step_proof', 'check_step_leaf',
          'chain_add_coupling', 'submit_coupling_proof', 'check_coupling_leaf',
          'chain_residuals', 'chain_undo', 'chain_ready', 'refute_target')
SKETCHER_TOOLS = ('check', 'continue_check', 'inspect_check', 'check_premises', 'run_model')
CHAIN_PROVER_TOOLS = ('read_artifact', 'check_step_leaf', 'submit_step_proof',
                      'check_coupling_leaf', 'submit_coupling_proof')

STAGE_TOOLS = {
    'direct': {'author': _READ + _CHECK + _PROOF + ('refute_target', 'check_temporal', 'check_theorem_goal', 'check_refinement_goal', 'wait_for_sketches', 'submit_ghost_protocol'),
               'judge': _REVIEW},
    'tlaps': {'author': _READ, 'judge': _REVIEW},
    # The ghost refinement pipeline (`inveil.ghost_refinement`): a level's model, then its migration.
    'ghost-model': {'author': _READ + _CHECK + ('check_level',), 'judge': _REVIEW},
    'ghost-migrate': {'author': _READ + _CHECK + _PROOF + ('submit_ghost_protocol', 'check_level', 'restore_certificate'),
                      'judge': _REVIEW},
    # The refinement chain pipeline (`inveil.pipeline.chain`): one session, the chain's steps then the head's
    # proof; the service refuses the step tools once the head is handed over (`CheckerService.chain_call`).
    'chain': {'author': _READ + _CHECK + _PROOF + _CHAIN, 'judge': _REVIEW, 'chain-prover': CHAIN_PROVER_TOOLS},
}
