#!/usr/bin/env python3
"""Bounded tests for A400000Evidence; no producer code or large regeneration."""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest

import A400000Evidence as E


class EvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = E.load_json(E.PRIVATE_FILE)

    def rejects_mutation(self, mutate):
        data = copy.deepcopy(self.data)
        mutate(data)
        with self.assertRaises(E.CertificateError):
            E.check_private_certificate(data)

    def test_full_certificate(self):
        report = E.check_private_certificate(self.data)
        self.assertEqual(report['subsets'], 128)
        self.assertEqual((report['demand'],report['capacity']), (35,83))
        self.assertEqual(report['single_deletions_peel'], 7)

    def test_small_geometry(self):
        self.assertTrue(E.check_small_geometry(self.data['prefix'])['terrain_deletion_nonleast'])

    def test_root_adjacency_empty_and_zero_height(self):
        self.assertEqual(E.fan([0],1,0),[])
        self.assertEqual(E.fan([0,0],2,0),[1])
        self.assertEqual(E.fan([0,0,0],3,0),[1,2])
        self.assertEqual(E.capacity([0,0],{2}),3)
        self.assertEqual(E.eligible([0,0],{1:[],2:[1]},2),set())
        self.assertEqual(E.neighborhood({},[]),set())
        self.assertEqual(E.peeling_order([0],{},[]),([],set()))

    def test_blocker_exit_matches_all_comparisons(self):
        for word in ([0], [0,0,0,0], [3,2,1,0], [0,1,1,2], [0,4,1,3,2]):
            for n in range(1,len(word)+1):
                for h in range(n+1):
                    self.assertEqual(E.fan(word,n,h),E.fan_with_blocker_exit(word,n,h))

    def test_weak_collinear_tie(self):
        # One-based n4,h1,j2,k3: both sides2. Source2 must count.
        self.assertTrue(E.visible([0,1,1,2],2,4,1))
        self.assertEqual(E.fan([0,1,1,2],4,1),[2,3])
        self.assertFalse(E.visible([0,1,1,2],2,4,0))

    def test_every_intermediate_visited_after_blocker(self):
        class Traced(list):
            def __init__(self, seq):
                super().__init__(seq)
                self.seen = []
            def __getitem__(self, key):
                self.seen.append(key)
                return super().__getitem__(key)
        terrain = Traced([0,100,100,0])
        self.assertFalse(E.visible(terrain,1,4,0))
        self.assertIn(2,terrain.seen)  # k3 visited after blocker k2

    def test_physical_route_dedup_and_unrestricted_low_relay(self):
        # Abstract fan fixture ONLY (not claimed canonical geometry).
        prefix=[0,1,1,4]
        fans={1:[],2:[1],3:[2],4:[2,3]}
        self.assertEqual(E.eligible(prefix,fans,4),{2,3})
        self.assertEqual(E.capacity(prefix,E.eligible(prefix,fans,4)),4)
        self.assertNotIn(1,E.eligible(prefix,fans,4))
        prefix=[0,1,1,1,4]
        fans={1:[],2:[1],3:[2],4:[3],5:[4]}
        self.assertEqual(E.eligible(prefix,fans,5),{3,4})
        self.assertEqual(E.eligible(prefix,fans,5,3),{4})

    def test_reject_boolean_height(self):
        self.rejects_mutation(lambda d:d['prefix'].__setitem__(1,True))

    def test_reject_float_capacity(self):
        self.rejects_mutation(lambda d:d['resource_capacities'].__setitem__('2',2.0))

    def test_reject_boolean_trial_count(self):
        self.rejects_mutation(lambda d:d['all_trial_counts']['2'][0].__setitem__(1,True))

    def test_reject_missing_lower_trial(self):
        self.rejects_mutation(lambda d:d['all_trial_counts']['16'].pop(2))

    def test_reject_incomplete_or_repeated_fan(self):
        self.rejects_mutation(lambda d:d['all_selected_fans']['16'].pop(0))
        self.rejects_mutation(lambda d:d['all_selected_fans']['16'].append(15))

    def test_reject_incomplete_neighborhood_and_wrong_private_capacity(self):
        self.rejects_mutation(lambda d:d['eligibility']['112'].pop(0))
        self.rejects_mutation(lambda d:d['private_capacities'].__setitem__('43',1))

    def test_reject_duplicate_subset_and_wrong_total(self):
        self.rejects_mutation(lambda d:d['all128_subset_Hall_certificates'].__setitem__(1,d['all128_subset_Hall_certificates'][0]))
        self.rejects_mutation(lambda d:d.__setitem__('capacity',84))

    def test_reject_wrong_peel_order(self):
        self.rejects_mutation(lambda d:d['single_deletion_elimination_certificates']['43'][0].__setitem__('event',91))

    def test_reject_wrong_scope_or_claim(self):
        self.rejects_mutation(lambda d:d['scope'].__setitem__('independently_regenerated_N',113))
        self.rejects_mutation(lambda d:d.__setitem__('not_refuted','Hall refuted'))

    def test_parser_rejects_duplicate_keys_and_nonfinite(self):
        for text in ['{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}']:
            with tempfile.TemporaryDirectory() as directory:
                path=Path(directory)/'bad.json'
                path.write_text(text)
                with self.assertRaises(E.CertificateError):
                    E.load_json(path)

    def test_selected_equality_not_leastness(self):
        with self.assertRaises(E.CertificateError):
            E.literal_history([0,1,2])
        fans,_=E.literal_history([0,1,2],set())
        self.assertEqual(fans[3],[1,2])

    def test_import_inertness(self):
        spec=importlib.util.spec_from_file_location('inert_evidence',Path(E.__file__))
        module=importlib.util.module_from_spec(spec)
        output=io.StringIO()
        # Loading never opens data, starts CLI, or writes output.
        from unittest.mock import patch
        with patch('builtins.open',side_effect=AssertionError('import performed IO')):
            with contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
                spec.loader.exec_module(module)
        self.assertEqual(output.getvalue(),'')


if __name__=='__main__':
    unittest.main()
