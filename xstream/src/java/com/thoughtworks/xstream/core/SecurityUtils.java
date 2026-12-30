/*
 * Copyright (C) 2021, 2022 XStream Committers.
 * All rights reserved.
 *
 * The software in this package is published under the terms of the BSD
 * style license a copy of which has been included with this distribution in
 * the LICENSE.txt file.
 *
 * Created on 21. September 2021 by Joerg Schaible
 */
package com.thoughtworks.xstream.core;

import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.Collection;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;

import com.thoughtworks.xstream.XStream;
import com.thoughtworks.xstream.converters.ConversionException;
import com.thoughtworks.xstream.converters.UnmarshallingContext;
import com.thoughtworks.xstream.security.InputManipulationException;


/**
 * Utility functions for security issues.
 *
 * @author J&ouml;rg Schaible
 * @since 1.4.19
 */
public class SecurityUtils {

    /**
     * The maximum number of redundant visits of shared elements accepted for the calculation of a hash code.
     */
    private static final long MAX_REDUNDANT_VISITS = 1000000L;
    private static final Object IN_PROGRESS = new Object();
    private static final Class OPTIONAL_TYPE = JVM.loadClassForName("java.util.Optional");
    private static final Method OPTIONAL_OR_ELSE;
    static {
        Method method = null;
        if (OPTIONAL_TYPE != null) {
            try {
                method = OPTIONAL_TYPE.getMethod("orElse", new Class[]{Object.class});
            } catch (final NoSuchMethodException e) {
                // not available
            } catch (final SecurityException e) {
                // not accessible
            }
        }
        OPTIONAL_OR_ELSE = method;
    }

    /**
     * Check the consumed time adding elements to collections or maps.
     * 
     * Every custom converter should call this method after an unmarshalled element has been added to a collection or
     * map. In case of an attack the operation will take too long, because the calculation of the hash code or the
     * comparison of the elements in the collection operate on recursive structures.  
     * 
     * @param context the unmarshalling context
     * @param start the timestamp just before the element was added to the collection or map
     * @since 1.4.19
     */
    public static void checkForCollectionDoSAttack(final UnmarshallingContext context, final long start) {
        final int diff = (int)((System.currentTimeMillis() - start) / 1000);
        if (diff > 0) {
            final Integer secondsUsed = (Integer)context.get(XStream.COLLECTION_UPDATE_SECONDS);
            if (secondsUsed != null) {
                final Integer limit = (Integer)context.get(XStream.COLLECTION_UPDATE_LIMIT);
                if (limit == null) {
                    throw new ConversionException("Missing limit for updating collections.");
                }
                final int seconds = secondsUsed.intValue() + diff;
                if (seconds > limit.intValue()) {
                    throw new InputManipulationException(
                        "Denial of Service attack assumed. Adding elements to collections or maps exceeds " + limit.intValue() + " seconds.");
                }
                context.put(XStream.COLLECTION_UPDATE_SECONDS, new Integer(seconds));
            }
        }
    }

    /**
     * Check the effort to calculate the hash code of an element before it is added to a hash based collection or map.
     *
     * Every custom converter should call this method before an unmarshalled element is added to a hash based set or
     * used as key in a hash based map. The hash code of collections, maps, map entries and optionals is calculated
     * recursively from their content. A structure that references the same elements multiple times forces this
     * calculation to visit the shared elements again for each reference, i.e. the effort grows exponentially with the
     * nesting depth. This method determines the number of these visits without performing them by inspecting every
     * element only once. The check is only active if the context has a limit for updating collections.
     *
     * @param context the unmarshalling context
     * @param element the element that is about to be added to a hash based collection or used as key in a hash based
     *            map
     * @throws InputManipulationException if the calculation of the hash code requires too many redundant visits of
     *             shared elements
     */
    public static void checkForHashCodeDoSAttack(final UnmarshallingContext context, final Object element) {
        if (!isContainer(element)) {
            return;
        }
        if (context.get(XStream.COLLECTION_UPDATE_LIMIT) == null) {
            return;
        }

        // number of visits the hash code calculation performs for an element, IN_PROGRESS while it is inspected
        final Map visitsOfElements = new IdentityHashMap();
        final List stack = new ArrayList();
        long redundantVisits = 0;
        visitsOfElements.put(element, IN_PROGRESS);
        stack.add(new Visit(element));
        while (!stack.isEmpty()) {
            final Visit visit = (Visit)stack.get(stack.size() - 1);
            if (visit.children.hasNext()) {
                final Object child = visit.children.next();
                if (!isContainer(child)) {
                    ++visit.count;
                } else {
                    final Object visits = visitsOfElements.get(child);
                    if (visits == null) {
                        visitsOfElements.put(child, IN_PROGRESS);
                        stack.add(new Visit(child));
                    } else if (visits != IN_PROGRESS) {
                        // shared element, the hash code calculation visits it and its complete content again
                        final long count = ((Long)visits).longValue();
                        visit.count += count;
                        redundantVisits += count;
                        if (redundantVisits > MAX_REDUNDANT_VISITS) {
                            throw new InputManipulationException(
                                "Denial of Service attack assumed. Calculating the hash code of an element exceeds "
                                    + MAX_REDUNDANT_VISITS
                                    + " redundant visits of shared elements.");
                        }
                    }
                    // else: recursive reference, the hash code calculation will result in a StackOverflowError
                }
            } else {
                stack.remove(stack.size() - 1);
                visitsOfElements.put(visit.element, new Long(visit.count));
                if (!stack.isEmpty()) {
                    ((Visit)stack.get(stack.size() - 1)).count += visit.count;
                }
            }
        }
    }

    private static boolean isContainer(final Object element) {
        return element instanceof Collection
            || element instanceof Map
            || element instanceof Map.Entry
            || element != null && OPTIONAL_OR_ELSE != null && element.getClass() == OPTIONAL_TYPE;
    }

    private static List children(final Object container) {
        final List children = new ArrayList();
        try {
            if (container instanceof Collection) {
                for (final Iterator iter = ((Collection)container).iterator(); iter.hasNext();) {
                    children.add(iter.next());
                }
            } else if (container instanceof Map) {
                for (final Iterator iter = ((Map)container).entrySet().iterator(); iter.hasNext();) {
                    final Map.Entry entry = (Map.Entry)iter.next();
                    children.add(entry.getKey());
                    children.add(entry.getValue());
                }
            } else if (container instanceof Map.Entry) {
                final Map.Entry entry = (Map.Entry)container;
                children.add(entry.getKey());
                children.add(entry.getValue());
            } else if (isContainer(container)) {
                children.add(OPTIONAL_OR_ELSE.invoke(container, new Object[]{null}));
            }
        } catch (final RuntimeException e) {
            // content cannot be inspected, e.g. the element is still under construction
            children.clear();
        } catch (final IllegalAccessException e) {
            children.clear();
        } catch (final InvocationTargetException e) {
            children.clear();
        }
        return children;
    }

    private static final class Visit {
        final Object element;
        final Iterator children;
        long count;

        Visit(final Object element) {
            this.element = element;
            children = SecurityUtils.children(element).iterator();
            count = 1;
        }
    }
}
